"""Run a function in CPython and check its specification on the way.

The contract, the loop invariants and measures, the assertions of proof blocks, and the preconditions of calls are
evaluated. Each one that is false is a `Failure`, described in the same words as the obligation of the verifier.
"""
from __future__ import annotations

import ast
import copy
import dataclasses
import inspect
import sys
import types
import typing
from collections.abc import Callable, Collection, Iterable, Iterator, Sequence
from types import CodeType, FrameType, TracebackType
from typing import Any, NoReturn

from adder import Mut
from adder.tool.replay.failure import Claim, Failure, contains
from adder.tool.replay.instrument import BEFORE, MEASURE, MONITOR, Formula, Instrument, clauses, function, functions, parameters
from adder.tool.replay.values import conforms, field_hints
from adder.tool.source import SourceFile, Span
from adder.tool.types.symbols import contract_block

RUN_STEPS = 100_000
LAST_STEPS = 1_000                              # after a loop has made no progress
SHOWN = 200                                     # characters of a value in a message
FRAMES = 50                                     # how far to look for a call with the same arguments
WATCHED_ROUNDS = 32                             # rounds of a loop without a measure before its states are compared
LIMITS = (MemoryError, OverflowError, RecursionError)       # of the machine: such a run says nothing
type Arguments = list[Any]


class Skipped(Exception):
    """The arguments do not satisfy the precondition."""


class Stop(BaseException):
    """Nothing after this point of the run means anything. No handler of the program can catch it."""


class OutOfSteps(Stop):
    """The run takes too long. It could still end."""


def shorten(text: str) -> str:
    return text if len(text) <= SHOWN else text[:SHOWN] + "..."


def shown(value: Any) -> str:
    return shorten(repr(value))


def _plain(measure: tuple[int, ...]) -> str:
    return shown(measure[0] if len(measure) == 1 else measure)


def smaller(new: Sequence[int], old: Sequence[int]) -> bool:
    """The order of measures, which has no infinite descent."""
    for a, b in zip(new, old, strict=True):
        if a != b:
            return 0 <= b and a < b
    return False


# --- contracts -------------------------------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True, slots=True)
class Clause:
    span: Span
    text: str
    holds: Callable[..., Any]


@dataclasses.dataclass(frozen=True, slots=True)
class Raises:
    exception: type[Exception]
    condition: Clause | None
    then: Clause | None


class Contract:
    """The contract of a function whose module has been executed in `namespace`.

    Clauses are functions of the arguments at entry, the arguments now, and the result or the exception.
    """

    def __init__(self, src: SourceFile, name: str, node: ast.FunctionDef, namespace: dict[str, Any]) -> None:
        self.src = src
        self.namespace = namespace
        owner, _, method = name.rpartition(".")
        self.function: Callable[..., Any] = getattr(namespace[owner], method) if owner else namespace[name]
        self.params = parameters(node)
        self.keywords = [a.arg for a in node.args.kwonlyargs]
        hints = typing.get_type_hints(self.function, namespace, include_extras=True)
        if owner:
            hints = {self.params[0]: namespace[owner], **hints}
        self.hints = [hints[p] for p in self.params]
        self.changed = [i for i, h in enumerate(self.hints) if typing.get_origin(h) is Mut]
        self.result = hints["return"]
        block = contract_block(node)
        body = block.body if block is not None else []
        self.requires = [self._clause(c.args[0]) for c in clauses(body, "requires")]
        self.ensures = [self._clause(c.args[0]) for c in clauses(body, "ensures")]
        self.decreases = [self._clause(a) for c in clauses(body, "decreases") for a in c.args]
        self.raises = [Raises(eval(ast.unparse(c.args[0]), namespace), self._clause(c.args[1]) if len(c.args) > 1 else None,
                              self._clause(c.keywords[0].value) if c.keywords else None) for c in clauses(body, "raises")]

    def _clause(self, expr: ast.expr) -> Clause:
        result = "_adder_result"
        if isinstance(expr, ast.Lambda):
            args = expr.args.posonlyargs + expr.args.args
            result, expr = args[0].arg, expr.body
        body = function([BEFORE, *self.params, result], Formula(self.params, {}).of(expr))
        whole = ast.fix_missing_locations(ast.Expression(ast.copy_location(body, expr)))
        return Clause(self.src.span(expr), self.src.segment(expr), eval(compile(whole, self.src.path, "eval"), self.namespace))

    def call(self, args: Arguments) -> Any:
        count = len(args) - len(self.keywords)
        return self.function(*args[:count], **dict(zip(self.keywords, args[count:], strict=True)))

    def shown(self, args: Sequence[Any]) -> str:
        count = len(args) - len(self.keywords)
        parts = [*map(repr, args[:count]), *(f"{k}={v!r}" for k, v in zip(self.keywords, args[count:], strict=True))]
        return f"{self.function.__qualname__}({', '.join(parts)})"

    @property
    def codes(self) -> Iterator[CodeType]:
        """The code of the function and of its clauses, with everything that is nested in them."""
        found = [*self.requires, *self.ensures, *self.decreases, *(c for r in self.raises for c in (r.condition, r.then) if c)]
        waiting: list[CodeType] = [typing.cast(Any, f).__code__ for f in (self.function, *(c.holds for c in found))]
        while waiting:
            code = waiting.pop()
            yield code
            waiting += [c for c in code.co_consts if isinstance(c, CodeType)]


# --- what the instrumented program calls ------------------------------------------------------------------------

class Loop:
    """One execution of a loop."""

    def __init__(self, monitor: Monitor, span: Span) -> None:
        self.monitor = monitor
        self.span = span
        self.rounds = 0
        self.consumed: list[Any] = []
        self.measure: tuple[int, ...] | None = None
        self.seen: dict[str, Any] | None = None

    def over[T](self, source: Iterable[T]) -> Iterator[T]:
        for item in source:
            yield item
            self.consumed.append(item)

    def head(self, invariants: Sequence[tuple[int, Callable[[], bool]]]) -> None:
        kind = "invariant preserved" if self.rounds else "invariant on entry"
        when = f"after {self.rounds} round{'s' if self.rounds > 1 else ''}" if self.rounds else "before the first round"
        for clause, holds in invariants:
            self.monitor.check(kind, clause, holds, f"is false {when}")
        self.rounds += 1

    def turn(self, measure: Callable[[], tuple[int, ...]] | None) -> None:
        """Whether the loop makes progress."""
        monitor = self.monitor
        if measure is not None:
            old, self.measure = self.measure, monitor.measured(measure)
            if self.measure is not None and old is not None and not smaller(self.measure, old):
                monitor.fail("termination", self.span, "", f"the measure goes from {_plain(old)} to {_plain(self.measure)}{monitor.state()}")
                monitor.steps = min(monitor.steps, LAST_STEPS)
        elif self.rounds > WATCHED_ROUNDS:                      # Brent's algorithm: compare with the state at a power of two
            state = monitor.variables()
            if state == self.seen:
                monitor.fail("termination", self.span, "", f"the loop comes back to the same state{monitor.state()}")
                raise Stop
            if self.rounds & self.rounds - 1 == 0:
                self.seen = copy.deepcopy(state)


def _operation(error: Exception) -> tuple[str, ...]:
    """The kinds of the obligations that an operation does not raise this exception."""
    match error:
        case AssertionError():
            return "assertion", "unreachable"
        case TypeError():
            return ("one character",)
        case ValueError():
            return "no ValueError", "equal lengths"
        case _:
            return (f"no {type(error).__name__}",)


def _frame(depth: int) -> FrameType:
    """The frame of a caller: 0 is the function that asks."""
    frame = inspect.currentframe()
    for _ in range(depth + 1):
        assert frame is not None
        frame = frame.f_back
    assert frame is not None
    return frame


class Monitor:
    """Counts the steps of a run and collects its failures."""

    copy = staticmethod(copy.deepcopy)

    def __init__(self, program: Program) -> None:
        self.program = program
        self.begin(RUN_STEPS)

    def begin(self, steps: int) -> None:
        self.failures: list[Failure] = []
        self.steps = steps

    def step(self) -> None:
        self.steps -= 1
        if self.steps < 0:
            raise OutOfSteps

    def loop(self, clause: int) -> Loop:
        return Loop(self, self.program.clauses[clause][0])

    def fail(self, kind: str, span: Span, text: str, what: str) -> None:
        self.failures.append(Failure((Claim(kind, span, text),), what))

    def check(self, kind: str, clause: int, holds: Callable[[], bool], what: str = "is false") -> None:
        span, text = self.program.clauses[clause]
        try:
            value = holds()
        except LIMITS:
            raise
        except Exception as error:
            self.undefined(error)
            return
        if not value:
            self.fail(kind, span, text, what + self.state())

    def measured(self, measure: Callable[[], tuple[int, ...]] | None) -> tuple[int, ...] | None:
        try:
            return None if measure is None else measure()
        except LIMITS:
            raise
        except Exception as error:
            self.undefined(error)
            return None

    def undefined(self, error: Exception) -> None:
        """An exception inside a specification."""
        self._raised(error, (), " in the specification")

    def escaped(self, error: Exception) -> None:
        self._raised(error, (Claim("raises", self.program.header, f"{type(error).__name__} is "),), "")

    def _raised(self, error: Exception, others: tuple[Claim, ...], where: str) -> None:
        span = self.program.position_of(error.__traceback__)
        if span is not None and not isinstance(error, (NameError, *LIMITS)):    # a ghost name can be without a value
            claims = *(Claim(kind, span) for kind in _operation(error)), *others
            self.failures.append(Failure(claims, f"raises {shown(error)}{where}"))

    # --- calls and records ----------------------------------------------------------------------------------

    def enter(self, name: str, args: tuple[Any, ...]) -> None:
        """A function starts. If the watched function called it, check what the caller owes."""
        self.step()
        caller = _frame(2)
        program = self.program
        if caller.f_code not in program.codes:
            return
        contract = program.contract(name)

        def wrong(kind: str, text: str = "", why: str = "") -> NoReturn:
            """The callee can do anything now, so the run ends."""
            self.fail(kind, program.span_of(caller), text, f"calls {shorten(contract.shown(args))}{why}")
            raise Stop

        if any(a is args[i] for i in contract.changed for j, a in enumerate(args) if i != j):
            wrong("disjoint")
        if not all(map(conforms, args, contract.hints)):
            wrong("refinement")
        for clause in contract.requires:
            if not clause.holds(args, *args, None):
                wrong("precondition", f"{name} requires {clause.text}")
        frame = program.watched_frame(caller)
        if name not in program.recursive or frame is None:
            return
        old = frame.f_locals.get(MEASURE)
        new = tuple(c.holds(args, *args, None) for c in contract.decreases)
        if old is not None and len(new) == len(old):
            if not smaller(new, old):
                wrong("termination", why=f": the measure goes from {_plain(old)} to {_plain(new)}")
        elif contract is program.watching:
            for _ in range(FRAMES):
                if frame is not None and frame.f_locals.get(BEFORE) == args:
                    wrong("termination", why=" again before it returns")
                frame = program.watched_frame(frame.f_back) if frame is not None else None

    def built(self, record: Any) -> None:
        caller = _frame(3)                                      # this method, `__post_init__`, `__init__`
        while caller.f_back is not None and caller.f_globals.get("__name__") == "dataclasses":     # `replace`
            caller = caller.f_back
        if caller.f_code not in self.program.codes:
            return
        for name, hint in field_hints(typing.cast(Any, type(record))).items():
            value = getattr(record, name)
            if not conforms(value, hint):
                self.fail("refinement", self.program.span_of(caller), f"{name}:", f"makes {name} = {shown(value)}")
                raise Stop

    # --- the state of the watched function -------------------------------------------------------------------

    def variables(self) -> dict[str, Any]:
        frame = self.program.watched_frame(_frame(1))
        return {n: v for n, v in frame.f_locals.items() if not n.startswith("_adder")} if frame is not None else {}

    def state(self) -> str:
        before = dict(zip(self.program.watching.params, self.program.given, strict=True))
        parts = [f"{n} = {v!r}" for n, v in sorted(self.variables().items()) if n not in before or v != before[n]]
        return shorten(f" with {', '.join(parts)}") if parts else ""


class Program:
    """A module with one watched function. `recursive` has the functions that it calls and that can call it back."""

    def __init__(self, src: SourceFile, name: str, recursive: Collection[str] = ()) -> None:
        self.src = src
        self.name = name
        self.recursive = recursive
        self.given: Arguments = []
        tree = ast.parse(src.text)
        self.nodes = functions(ast.parse(src.text))
        instrument = Instrument(src, functions(tree)[name])
        instrument.visit(tree)
        self.clauses = instrument.clauses
        self.monitor = Monitor(self)
        module = types.ModuleType("_adder_program")
        sys.modules[module.__name__] = module                   # where dataclasses look up their annotations
        self.namespace = module.__dict__
        self.namespace[MONITOR] = self.monitor
        self.codes: frozenset[CodeType] = frozenset()           # nothing is checked while the module is imported
        exec(compile(ast.fix_missing_locations(tree), src.path, "exec"), self.namespace)
        self._contracts: dict[str, Contract] = {}
        self.watching = self.contract(name)
        self.codes = frozenset(self.watching.codes)

    def contract(self, name: str) -> Contract:
        if name not in self._contracts:
            self._contracts[name] = Contract(self.src, name, self.nodes[name], self.namespace)
        return self._contracts[name]

    # --- positions --------------------------------------------------------------------------------------------

    @property
    def header(self) -> Span:
        """The place of the obligations that belong to the function as a whole."""
        span = self.src.span(self.nodes[self.name])
        return Span(span.file, span.line, span.col, span.line, len(self.src.lines[span.line - 1].rstrip()) + 1)

    def watched_frame(self, frame: FrameType | None) -> FrameType | None:
        """The innermost call of the watched function."""
        own = typing.cast(Any, self.watching.function).__code__
        while frame is not None and frame.f_code is not own:
            frame = frame.f_back
        return frame

    def span_of(self, frame: FrameType, instruction: int | None = None) -> Span:
        at = (frame.f_lasti if instruction is None else instruction) // 2
        line, end_line, col, end_col = list(frame.f_code.co_positions())[at]
        line = line or 1
        end_line = end_line or line
        return Span(self.src.path, line, self.src.char_col(line, col or 0) + 1, end_line, self.src.char_col(end_line, end_col or 0) + 1)

    def position_of(self, trace: TracebackType | None) -> Span | None:
        """Where the watched function was, the last time that it occurs in a traceback."""
        found: Span | None = None
        while trace is not None:
            if trace.tb_frame.f_code in self.codes:
                found = self.span_of(trace.tb_frame, trace.tb_lasti)
            trace = trace.tb_next
        return found

    def replaced(self, error: BaseException) -> list[Exception]:
        """The exceptions that were on their way out when a `finally` block raised the next one. The first comes first."""
        earlier = error.__context__
        there, here = (self.position_of(e.__traceback__) if e is not None else None for e in (earlier, error))
        if not isinstance(earlier, Exception) or there is None or here is None:
            return []
        for node in ast.walk(self.nodes[self.name]):
            if isinstance(node, ast.Try) and node.finalbody and contains(self.src.span(node), there):
                final = [self.src.span(s) for s in node.finalbody]
                if not any(contains(s, there) for s in final) and any(contains(s, here) for s in final):
                    return [*self.replaced(earlier), earlier]
        return []

    # --- running ------------------------------------------------------------------------------------------------

    def run(self, args: Sequence[Any], steps: int = RUN_STEPS) -> list[Failure]:
        """Call the function and check everything. Raises `Skipped` or `OutOfSteps` if that says nothing."""
        self.given = list(args)
        self.monitor.begin(steps)
        try:
            self._run(self.given, copy.deepcopy(self.given))
        except (OutOfSteps, *LIMITS) as error:
            if not self.monitor.failures:
                raise OutOfSteps from error
        except Stop:
            pass
        return self.monitor.failures

    def _run(self, before: Arguments, now: Arguments) -> None:
        contract, monitor = self.watching, self.monitor
        if not all(map(conforms, before, contract.hints)):
            raise Skipped
        try:
            if not all(c.holds(before, *before, None) for c in contract.requires):
                raise Skipped
            expected = [r for r in contract.raises if r.condition is None or r.condition.holds(before, *before, None)]
        except (Skipped, *LIMITS):
            raise
        except Exception as error:
            monitor.undefined(error)
            return
        try:
            result = contract.call(now)
        except LIMITS:
            raise
        except Exception as error:
            for earlier in self.replaced(error):
                if type(earlier) not in [r.exception for r in contract.raises]:
                    monitor.escaped(earlier)
            declared = [r for r in expected if type(error) is r.exception]
            if not declared:
                monitor.escaped(error)
            for then in [r.then for r in declared if r.then is not None]:
                self._promise("raises", then, before, now, error, f"raises {shown(error)}")
        else:
            what = f"returns {shown(result)}"
            for missed in expected:
                if missed.condition is not None:
                    text = f"{missed.exception.__name__} is raised if {missed.condition.text}"
                    monitor.fail("raises", missed.condition.span, text, what)
            if not conforms(result, contract.result):
                monitor.fail("refinement", self.header, "the returned value", what)
            for clause in contract.ensures:
                self._promise("postcondition", clause, before, now, result, what)
        for name, hint, value in zip(contract.params, contract.hints, now, strict=True):
            if not conforms(value, hint):
                monitor.fail("refinement", self.header, name, f"leaves {name} = {shown(value)}")

    def _promise(self, kind: str, clause: Clause, before: Arguments, now: Arguments, value: Any, what: str) -> None:
        try:
            holds = clause.holds(before, *now, value)
        except LIMITS:
            raise
        except Exception as error:
            self.monitor.undefined(error)
            return
        if not holds:
            changed = [f"{n} = {shown(b)}" for n, a, b in zip(self.watching.params, before, now, strict=True) if a != b]
            self.monitor.fail(kind, clause.span, clause.text, f"{what} and leaves {', '.join(changed)}" if changed else what)
