"""Run a function in CPython and check its specification on the way.

The contract, the loop invariants and measures, the assertions of proof blocks, and the preconditions of calls are
evaluated. Each one that is false is a `Failure`, described in the same words as the obligation of the verifier.
"""
from __future__ import annotations

import ast
import builtins
import copy
import enum
import inspect
import sys
import types
import typing
import warnings
from collections.abc import Awaitable, Callable, Collection, Coroutine, Iterable, Iterator, Mapping, Sequence
from functools import partial
from types import CodeType, FrameType, TracebackType
from typing import Any, NoReturn

from sibon import Call, aio, calls
from sibon.tool.replay.contract import Arguments, Clause, Contract, Raises, shorten, shown
from sibon.tool.replay.failure import Claim, Failure, contains
from sibon.tool.replay.instrument import BEFORE, ITEM, MEASURE, MONITOR, QUANTIFIER, Instrument, functions, passing, reading
from sibon.tool.replay.trusted import Lines, StandIns
from sibon.tool.replay.values import Quantifiers, Undecided, Values, broken, capability_of, conforms, data_class, difference, field_hints, item, meaning, separate, weight
from sibon.tool.source import SourceFile, Span
from sibon.tool.surface.blocks import Position, is_rule, parse
from sibon.tool.surface.names import ERRORS
from sibon.tool.surface.plain import NEW

RUN_STEPS = 100_000
LARGEST_EXPONENT = 100_000
ANSWER_STEPS = 20                               # for each value that is tried as an answer
LAST_STEPS = 1_000                              # after a loop has made no progress
FRAMES = 50                                     # how far to look for a call with the same arguments
WATCHED_ROUNDS = 32                             # rounds of a loop without a measure before its states are compared
LIMITS = (MemoryError, OverflowError, RecursionError)       # of the machine: such a run says nothing


class Skipped(Exception):
    """The arguments do not satisfy the precondition."""


class Stop(BaseException):
    """Nothing after this point of the run means anything. No handler of the program can catch it."""


class OutOfSteps(Stop):
    """The run takes too long. It could still end."""


class NoAnswer(Stop):
    """A trusted function does not run, and nothing was found that its contract allows."""


def _plain(measure: tuple[int, ...]) -> str:
    return shown(measure[0] if len(measure) == 1 else measure)


def smaller(new: Sequence[int], old: Sequence[int]) -> bool:
    """The order of measures, which has no infinite descent."""
    for a, b in zip(new, old):
        if a != b:
            return 0 <= b and a < b
    return False


# --- what the instrumented program calls ------------------------------------------------------------------------

def _counting(source: Any) -> tuple[int, int]:
    """The first number of a `range` or an `enumerate`, and the distance to the next."""
    if type(source) is enumerate:
        arguments: Any = source.__reduce__()[1]
        return arguments[1], 1
    return (source.start, source.step) if type(source) is range else (0, 1)


class Loop:
    """One execution of a loop."""

    def __init__(self, monitor: Monitor, span: Span) -> None:
        self.monitor = monitor
        self.span = span
        self.rounds = 0
        self.consumed: list[Any] = []
        self.text = False                                       # whether the loop goes through a text
        self.following: Callable[[], int] = lambda: 0           # what the counter would be in the coming round
        self.measure: tuple[int, ...] | None = None
        self.seen: dict[str, Any] | None = None

    def over[T](self, source: Iterable[T]) -> Iterator[T]:
        self.text = isinstance(source, str)
        start, step = _counting(source)
        self.following = lambda: start + len(self.consumed) * step
        for item in source:
            yield item
            self.consumed.append(item)

    def done(self) -> str | tuple[Any, ...]:
        return "".join(self.consumed) if self.text else tuple(self.consumed)

    def head(self, invariants: Sequence[tuple[int, Callable[[], bool]]]) -> None:
        kind = "invariant preserved" if self.rounds else "invariant on entry"
        when = f"after {self.rounds} round{'s' if self.rounds > 1 else ''}" if self.rounds else "before the first round"
        for clause, holds in invariants:
            self.monitor.check(kind, clause, holds, f"is false {when}")
        self.rounds += 1

    def turn(self, measure: Callable[[], tuple[Any, ...]] | None, leaving: bool = False) -> None:
        """Whether the loop makes progress. The measure needs a value only if there is a round."""
        monitor = self.monitor
        if leaving and self.rounds == 1:
            return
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
    above = type(error).__mro__
    kinds = tuple(f"no {c.__name__}" for c in above[:above.index(Exception)])      # a contract can declare a base
    match error:
        case AssertionError():
            return "assertion", "unreachable"
        case TypeError():
            return *kinds, "one character"
        case ValueError():
            return *kinds, "equal lengths", "shift is not negative"
        case _:
            return kinds


def _frame(depth: int) -> FrameType:
    """The frame of a caller: 0 is the function that asks."""
    frame = inspect.currentframe()
    for _ in range(depth + 1):
        assert frame is not None
        frame = frame.f_back
    assert frame is not None
    return frame


async def _in_turn(children: Sequence[Awaitable[Any]], shape: Callable[[list[Any]], Any]) -> Any:
    """The model of `gather`: every child runs to its end, one after the other, and then the first failure is raised."""
    results: list[Any] = []
    failures: list[tuple[int, Exception]] = []
    for index, child in enumerate(children):
        try:
            results.append(await child)
        except LIMITS:
            raise
        except Exception as error:
            failures.append((index, error))
    if failures:
        index, first = failures[0]                              # `Program.position_of` reads the index
        raise first
    return shape(results)


def finished(result: Any) -> Any:
    """The result of a coroutine. It never waits: `_in_turn` runs the children, and answers are given at once."""
    if not isinstance(result, Coroutine):
        return result
    try:
        typing.cast(Any, result).send(None)
    except StopIteration as end:
        return end.value
    raise AssertionError("a coroutine waits for something outside the program")


class Monitor:
    """Counts the steps of a run and collects its failures."""

    copy = staticmethod(copy.deepcopy)
    conforms = staticmethod(conforms)

    def __init__(self, program: Program) -> None:
        self.program = program
        self.running = True
        self.inner: list[Arguments] | None = None               # a list collects the calls of the watched function to itself
        self.begin(RUN_STEPS)

    def begin(self, steps: int) -> None:
        self.failures: list[Failure] = []
        self.undecided = False                                  # whether Python could not tell if a clause holds
        self.steps = steps
        self.made: list[tuple[Any, str, Call[*tuple[Any, ...], Any]]] = []     # the calls of capabilities, in their order
        self.program.stand_ins.begin()

    def again(self, steps: int) -> None:
        """Evaluate more clauses about the run that has ended: its calls and their answers stay."""
        self.failures = []
        self.steps = steps

    def step(self, count: int = 1) -> None:
        if not self.running:                                    # an invariant is evaluated to make arguments
            return
        self.steps -= count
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
        except Undecided:
            self.undecided = True
            return
        except Exception as error:
            self.undefined(error)
            return
        if not value:
            self.fail(kind, span, text, what + self.state())

    def measured(self, measure: Callable[[], tuple[Any, ...]] | None) -> tuple[int, ...] | None:
        try:
            return None if measure is None else tuple(map(weight, measure()))
        except LIMITS:
            raise
        except Exception as error:
            self.undefined(error)
            return None

    def undefined(self, error: Exception) -> None:
        """An exception inside a specification."""
        self.check_origin(error)
        self._raised(error, (), " in the specification")

    def check_origin(self, error: BaseException | None = None) -> None:
        """A handler must never see an error of the monitor as an exception of the program."""
        if error is None:
            error = sys.exception()
        if not isinstance(error, TypeError):
            return
        trace = error.__traceback__
        while trace is not None and trace.tb_next is not None:
            trace = trace.tb_next
        if trace is None or trace.tb_frame.f_globals is self.program.namespace:
            return
        if trace.tb_frame.f_code is Monitor.answer.__code__ and any(
                answer.value is error for _, answer in self.program.stand_ins.given.values()):
            return
        raise NoAnswer from error

    def escaped(self, error: Exception) -> None:
        if self.program.watching.trusted:
            text = f"{type(error).__name__} is not declared by `raises`"
            self.fail("raises", self.program.header, text, f"raises {shown(error)}")
            return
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
        program = self.program
        caller, children = _frame(2), list[int]()
        while caller.f_code is _in_turn.__code__ and caller.f_back is not None:
            children.insert(0, caller.f_locals["index"])
            caller = caller.f_back
        if caller.f_code not in program.codes:
            return
        contract = program.contract(name)

        def wrong(kind: str, text: str = "", why: str = "") -> NoReturn:
            """The callee can do anything now, so the run ends."""
            self.fail(kind, program.inside(program.span_of(caller), children), text, f"calls {contract.brief(args)}{why}")
            raise Stop

        if any(_object(a) is args[i] for i in contract.changed for j, a in enumerate(args) if i != j):
            wrong("disjoint")
        this = program.objects.get(caller.f_code)               # a method can call others on its own object in the middle of a change
        own = this is not None and bool(args) and caller.f_locals.get(this) is args[0]
        wrongs = [a for a, hint in zip(args, contract.midway if own else contract.allowed, strict=True) if not conforms(a, hint)]
        if wrongs:
            kind, text = broken(wrongs) or ("", "")
            wrong("refinement") if kind != "class invariant" else wrong(kind, text, f" while {text} is false")
        for clause in contract.requires:
            if not clause.holds(args, *args, None):
                wrong("precondition", f"{name} requires {clause.text}")
        frame = program.watched_frame(caller)
        if name not in program.recursive or frame is None:
            return
        old = frame.f_locals.get(MEASURE)
        new = tuple(weight(c.holds(args, *args, None)) for c in contract.decreases)
        if old and new:
            if not smaller(new, old):
                wrong("termination", why=f": the measure goes from {_plain(old)} to {_plain(new)}")
        elif contract is program.watching:
            for _ in range(FRAMES):
                if frame is not None and frame.f_locals.get(BEFORE) == args:
                    wrong("termination", why=" again before it returns")
                frame = program.watched_frame(frame.f_back) if frame is not None else None
        if self.inner is not None and contract is program.watching:
            self.inner.append(copy.deepcopy(list(args)))

    def answer(self, name: str, args: tuple[Any, ...]) -> Any:
        """What a trusted function that does not run could return or raise."""
        found = self.program.stand_ins.answer(self.program.contract(name), args, partial(self.step, ANSWER_STEPS))
        if found is None:
            raise NoAnswer
        if self.program.contract(name).declared:
            ok = not isinstance(found.value, Exception)
            self.made.append((args[0], name.rpartition(".")[2], Call(copy.deepcopy(args[1:]), found.value if ok else None, ok)))
        if isinstance(found.value, Exception):
            raise found.value.with_traceback(None)
        return found.value

    def mark(self) -> int:
        return len(self.made)

    def calls(self, function: Callable[[Any], Any], method: Any, start: int) -> Any:
        """`calls(c.m)`, unless the module has a function of its own with this name."""
        if function is not calls:
            return function(method)
        frame = self.program.watched_frame(_frame(1))
        if frame is not None and sum(frame.f_locals.get(p) is method.__self__ for p in self.program.watching.params) > 1:
            raise Stop                                          # which of the parameters a call went through is not recorded
        return tuple(call for owner, name, call in self.made[start:] if owner is method.__self__ and name == method.__name__)

    def gather(self, *children: Awaitable[Any]) -> Awaitable[Any]:
        borrowed = [[*self._borrowed(child)] for child in children]
        for i, own in enumerate(borrowed):
            for value, changes in own:
                if changes and any(value is other for j, rest in enumerate(borrowed) if i != j for other, _ in rest):
                    caller = _frame(1)
                    if caller.f_code in self.program.codes:
                        self.fail("disjoint", self.program.span_of(caller), "", f"two calls share {shown(value)}, and one changes it")
                    raise Stop
        return _in_turn(children, tuple)

    def _borrowed(self, child: Any) -> Iterator[tuple[Any, bool]]:
        """The arguments of a coroutine that has not started, and whether it can change them."""
        values = child.cr_frame.f_locals
        if child.cr_code is _in_turn.__code__:
            for inner in values["children"]:
                yield from self._borrowed(inner)
            return
        contract = self.program.contract(child.cr_code.co_qualname)
        yield from ((_object(values[p]), i in contract.changed) for i, p in enumerate(contract.params))

    def gather_all(self, children: Iterable[Awaitable[Any]], /, *, limit: int | None = None) -> Awaitable[Any]:
        found = [*children]
        if limit is not None and limit < 1:
            caller = _frame(1)
            if caller.f_code in self.program.codes:
                self.fail("limit is at least 1", self.program.span_of(caller), "", f"has the limit {limit}")
            raise Stop
        return _in_turn(found, list)

    def exponent(self, n: int) -> int:
        """The right side of `**`. CPython would go on with a float if it is negative."""
        if n > LARGEST_EXPONENT:
            raise OutOfSteps
        if n < 0:
            caller = _frame(1)
            if caller.f_code in self.program.codes:
                self.fail("exponent is not negative", self.program.span_of(caller), "", f"has the exponent {n}")
            raise Stop
        return n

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
        found = broken(record)
        if found is not None:
            self.fail(found[0], self.program.span_of(caller), found[1], f"makes {shown(record)}, for which {found[1]} is false")
            raise Stop

    def upheld(self, clause: int, names: Sequence[str], owner: str | None) -> None:
        """Whether objects satisfy their invariants after a statement. A method can break those of its `owner`."""
        values = self.variables()
        for name in names:
            found = broken(values[name], whole=name != owner) if name in values else None
            if found is not None:
                kind, text = found
                what = f"makes {name} = {shown(values[name])}, for which {text.rstrip(':')} is {'false' if kind == 'class invariant' else 'wrong'}"
                self.fail(kind, self.program.clauses[clause][0], text, what)
                raise Stop

    # --- the state of the watched function -------------------------------------------------------------------

    def variables(self) -> dict[str, Any]:
        frame = self.program.watched_frame(_frame(1))
        return {n: v for n, v in frame.f_locals.items() if not n.startswith("_sibon")} if frame is not None else {}

    def state(self) -> str:
        before = dict(zip(self.program.watching.params, self.program.given, strict=True))
        parts = [f"{n} = {v!r}" for n, v in sorted(self.variables().items()) if n not in before or v != before[n]]
        return shorten(f" with {', '.join(parts)}") if parts else ""


class Program:
    """A module with one watched function. `recursive` has the functions that it calls and that can call it back.

    The bodies of trusted functions are arbitrary Python. They run only if `run_trusted`.
    """

    def __init__(self, src: SourceFile, name: str, recursive: Collection[str] = (), values: Values | None = None,
                 run_trusted: bool = False, escapes: Mapping[str, Sequence[str]] | None = None, helpers: Collection[str] = (),
                 parts: Collection[str] = (), passed: Collection[Position] = ()) -> None:
        self.src = src
        self.helpers = helpers                                  # their own object can be in the middle of a change
        self.name = name
        self.recursive = recursive
        self.escapes = escapes or {}                            # what functions raise without a clause
        self.given: Arguments = []
        self.now: Arguments = []                                # the arguments after the last run, and how it ended
        self.result: Any = None
        self.error: Exception | None = None
        self.returned = False                                   # whether the last run returned normally
        self.stand_ins = StandIns(values or Values())
        tree = passing(reading(parse(src)), passed)
        self.nodes = functions(passing(reading(parse(src)), passed))
        instrument = Instrument(src, functions(tree)[name], run_trusted)
        instrument.visit(tree)
        self.clauses = instrument.clauses
        self.monitor = Monitor(self)
        warnings.filterwarnings("ignore", "coroutine .* was never awaited", RuntimeWarning)     # a run can end before that
        module = types.ModuleType("_sibon_program")
        sys.modules[module.__name__] = module                   # where dataclasses look up their annotations
        self.namespace = module.__dict__
        self.namespace[MONITOR] = self.monitor
        self.namespace[NEW] = data_class
        self.namespace[ITEM] = item
        self.namespace[QUANTIFIER] = Quantifiers(values or Values())
        self.codes: frozenset[CodeType] = frozenset()           # nothing is checked while the module is imported
        exec(compile(ast.fix_missing_locations(tree), src.path, "exec"), self.namespace)
        for name_, value in [*self.namespace.items()]:
            if value in (aio.gather, aio.gather_all):
                self.namespace[name_] = getattr(self.monitor, value.__name__)
            if meaning(value) is not value:
                self.namespace[name_] = meaning(value)
            if isinstance(value, enum.EnumType) and value.__module__ == module.__name__:
                setattr(value, "__repr__", enum.Enum.__str__)   # as a program writes it
        self.monitor.running = False
        self._contracts: dict[str, Contract] = {}
        self.watching = self.contract(name)
        watched = [self.contract(n) for n in (name, *parts)]
        self.codes = frozenset(c for w in watched for c in w.codes)
        self.objects = {c: w.params[0] for w in watched if w.own for c in w.codes}
        self.lines = Lines(self.watching, self.nodes[name]) if self.watching.trusted else None
        self.exceptions = list(ERRORS) + [c for c in self.namespace.values() if isinstance(c, type) and issubclass(c, Exception)]

    def contract(self, name: str) -> Contract:
        if name not in self._contracts:
            self._contracts[name] = Contract(self.src, name, self.nodes[name], self.namespace, escapes=self.escapes.get(name, ()),
                                             helper=name in self.helpers)
        return self._contracts[name]

    # --- positions --------------------------------------------------------------------------------------------

    @property
    def header(self) -> Span:
        """The place of the obligations that belong to the function as a whole."""
        return self.src.header(self.nodes[self.name])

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
        return self.src.region(line, col or 0, end_line, end_col or 0)

    def position_of(self, trace: TracebackType | None) -> Span | None:
        """Where the watched function was, the last time that it occurs in a traceback."""
        found: Span | None = None
        children: list[int] = []
        previous: FrameType | None = None
        while trace is not None:
            frame = trace.tb_frame
            if frame.f_code in self.codes:
                found, children = self.span_of(frame, trace.tb_lasti), []
            elif frame.f_code is _in_turn.__code__ and frame is not previous:       # it raises the exception again
                children.append(frame.f_locals["index"])
            trace, previous = trace.tb_next, frame
        return found if found is None else self.inside(found, children)

    def inside(self, span: Span, children: Sequence[int]) -> Span:
        """The call that is the child with this position in an awaited `gather`, or in one of its children."""
        if not children:
            return span
        call: ast.expr | None = next((n.value for n in ast.walk(self.nodes[self.name]) if isinstance(n, ast.Await) and self.src.span(n) == span), None)
        for index in children:
            if not isinstance(call, ast.Call):
                return span
            call = call.args[0].elt if isinstance(call.args[0], ast.GeneratorExp) else call.args[index]
        return self.src.span(call) if call is not None else span

    @property
    def ending(self) -> object:
        """How the last run ended. Runs that end in different ways take different paths."""
        return type(self.error), frozenset((name, call.ok) for _, name, call in self.monitor.made)

    def replaced(self, error: BaseException) -> list[Exception]:
        """The exceptions that were on their way out when a `finally` block raised the next one. The first comes first."""
        if self.watching.trusted:
            return []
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
        now = separate(self.given)
        for i, hint in enumerate(self.watching.hints):
            if capability_of(hint) is not None:                 # different parameters have different histories
                now[i] = type(now[i])()
        self.returned = False
        self.now, self.result, self.error = now, None, None
        self.monitor.begin(steps)
        self.monitor.running = True
        try:
            self._run(self.given, now)
        except (OutOfSteps, *LIMITS) as error:
            if not self.monitor.failures:
                raise OutOfSteps from error
        except NoAnswer as error:
            if not self.monitor.failures:
                raise Skipped from error
        except Undecided as error:                              # what comes after it is not judged
            if not self.monitor.failures:
                raise Skipped from error
        except Stop:
            pass
        finally:
            self.monitor.running = False
        answers = self.stand_ins.described()
        return [Failure(f.claims, f"{f.what}, if {answers}") for f in self.monitor.failures] if answers else self.monitor.failures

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
        except Undecided as error:
            raise Skipped from error
        except Exception as error:
            monitor.undefined(error)
            return
        try:
            result = finished(contract.call(now))
        except LIMITS:
            raise
        except Exception as error:
            monitor.check_origin(error)
            for earlier in self.replaced(error):
                monitor.check_origin(earlier)
                if not self._may_leave(earlier, contract.raises):
                    monitor.escaped(earlier)
            self.error = error
            declared = self._may_leave(error, expected)
            matches = [c for c in self.exceptions if isinstance(error, c)]
            kinds = [c.__name__ for c in matches if not any(d is not c and issubclass(d, c) for d in matches)]
            if not declared:
                monitor.escaped(error)
            self._arguments(now)
            if declared and len(kinds) > 1:                     # a handler for the other one would catch it
                monitor.fail("raises", self.header, f"only one of {', '.join(kinds)}", f"raises {shown(error)}")
            for chosen in declared:
                if chosen.then is not None:
                    self._promise("raises", chosen.then, before, now, error, f"raises {shown(error)}")
                else:
                    self._unchanged(chosen, before, now, f"raises {shown(error)}")
            outcome: tuple[str, Any] = "raises", type(error).__name__
        else:
            outcome = "returns", result
            self.result = result
            what = f"returns {shown(result)}"
            self.returned = True
            self._arguments(now)
            for missed in expected:
                if missed.condition is not None:
                    text = f"{missed.exception.__name__} is raised if {missed.condition.text}"
                    monitor.fail("raises", missed.condition.span, text, what)
            if not conforms(result, contract.result):
                monitor.fail("refinement", self.header, "the returned value", what)
            for clause in contract.ensures:
                self._promise("postcondition", clause, before, now, result, what)
        if contract.trusted:
            self._again(before, outcome)

    def _may_leave(self, error: Exception, clauses: Sequence[Raises]) -> list[Raises]:
        """The clauses that allow an exception. Without a declaration, it has to come from a `raise` statement."""
        return [r for r in clauses if r.covers(error) and not (r.inferred and not self._is_raised(error))]

    def _raises_again(self, stmt: ast.Try, error: type[Exception]) -> bool:
        for handler in stmt.handlers:
            classes = handler.type.elts if isinstance(handler.type, ast.Tuple) else [handler.type]
            if any(isinstance(c, ast.Name) and issubclass(error, self.namespace.get(c.id) or getattr(builtins, c.id)) for c in classes):
                return any(isinstance(n, ast.Raise) and n.exc is None for s in handler.body for n in ast.walk(s))
        return False

    def _is_raised(self, error: Exception) -> bool:
        """Whether a `raise` statement of the watched function made an exception, or a call that lets it out in the same way."""
        trace, inner = error.__traceback__, None
        while trace is not None:
            if trace.tb_frame.f_code in self.codes:
                inner = trace
            trace = trace.tb_next
        if inner is None:
            return True
        at = self.span_of(inner.tb_frame, inner.tb_lasti)
        if any(isinstance(n, ast.Try) and self._raises_again(n, type(error)) and any(contains(self.src.span(s), at) for s in n.body)
               for n in ast.walk(self.nodes[self.name])):
            return True
        deeper = inner.tb_next
        while deeper is not None:
            name = deeper.tb_frame.f_code.co_qualname
            if deeper.tb_frame.f_code.co_filename == self.src.path and name in self.nodes:
                return type(error).__name__ in self.escapes.get(name, ()) or \
                    is_rule(self.name, self.nodes[self.name]) and any(c.covers(error) for c in self.contract(name).raises)
            deeper = deeper.tb_next
        return any(isinstance(n, ast.Raise) and self.src.span(n) == at for n in ast.walk(self.nodes[self.name]))

    def _arguments(self, now: Arguments) -> None:
        """Whether the arguments still have their types. The rest of the contract relies on that."""
        contract = self.watching
        for name, hint, value in zip(contract.params, contract.allowed, now, strict=True):
            if not conforms(value, hint):
                kind, text = broken(value) or ("refinement", name)
                self.monitor.fail(kind, self.header, text if kind == "class invariant" else name, f"leaves {name} = {shown(value)}")
                raise Stop

    def _unchanged(self, clause: Raises, before: Arguments, now: Arguments, what: str) -> None:
        """Without `then=`, an exception leaves everything as it was."""
        contract = self.watching
        for i in contract.changed:
            if capability_of(contract.hints[i]) is None and (part := difference(before[i], now[i])) is not None:
                path, old, new = part
                name = f"{contract.params[i]}{path}"
                self.monitor.fail("raises", self.header, f"{name} is unchanged when {clause.exception.__name__} is raised",
                                  f"{what} and leaves {name} = {shown(new)}, which was {shown(old)}")
                return

    def _again(self, args: Arguments, first: tuple[str, Any]) -> None:
        """Proofs treat a trusted function as a function of its arguments."""
        try:
            second = "returns", self.watching.call(separate(args))
        except LIMITS:
            raise
        except Exception as error:
            self.monitor.check_origin(error)
            second = "raises", type(error).__name__
        if first != second:
            self.monitor.fail("deterministic", self.header, "equal arguments give equal results",
                              f"{first[0]} {shown(first[1])}, and then {second[0]} {shown(second[1])}")

    def _promise(self, kind: str, clause: Clause, before: Arguments, now: Arguments, value: Any, what: str) -> None:
        try:
            holds = clause.holds(before, *now, value)
        except LIMITS:
            raise
        except Undecided:
            self.monitor.undecided = True
            return
        except Exception as error:
            self.monitor.undefined(error)
            return
        if not holds:
            changed = [f"{n} = {shown(b)}" for n, a, b in zip(self.watching.params, before, now, strict=True) if a != b]
            self.monitor.fail(kind, clause.span, clause.text, f"{what} and leaves {', '.join(changed)}" if changed else what)


def _object(argument: Any) -> Any:
    """What an argument shares with others: a method of an object shares the object."""
    return getattr(argument, "__self__", argument) if callable(argument) else argument
