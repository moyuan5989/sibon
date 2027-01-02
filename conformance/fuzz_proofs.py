"""Look for false proofs: change proved programs at random, and run every changed function that is still proved.

    fuzz_proofs.py [--seconds N] [--at-least N] [--programs N] [--seed N] [--generate KIND] [--trust] [--defect NAME]

A failure is a function that the verifier accepts and that breaks its contract, raises an undeclared exception,
fails an `assert`, an invariant or a precondition, or does not end in CPython. If some goals of a function are not
proved, its runs may fail, but not at a goal that is proved. It is also a failure if the solver is asked something else
about the function when the rest of its module is verified too. `--generate` takes programs without contracts from another
generator: a proof then says that a function ends without an exception. Those of "views" also claim something, which can be wrong. `--infer` takes away what the changed function
ensures and the clauses of its loops, and lets the checker look for the ones that it needs. `--trust` marks functions that the changed one
calls as trusted: the proof must then hold for everything that their contracts allow. Programs of the generators
"ownership" and "names" only call functions with mutable parameters, which cannot be trusted. `--defect` breaks the
verifier on purpose, to show that the fuzzer notices.
"""
from __future__ import annotations

import argparse
import ast
import copy
import dataclasses
import multiprocessing
import os
import random
import signal
import sys
import time
from collections import Counter
from collections.abc import Callable, Generator, Sequence
from contextlib import contextmanager
from functools import partial
from pathlib import Path
from typing import Any, cast

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from sibon.tool.bir import ir  # noqa: E402
from sibon.tool.replay.failure import Claim, Failure  # noqa: E402
from sibon.tool.replay.instrument import FUNCTIONS  # noqa: E402
from sibon.tool.replay.program import OutOfSteps, Program, Skipped  # noqa: E402
from sibon.tool.replay.triage import recursive_callees  # noqa: E402
from sibon.tool.replay.values import Values  # noqa: E402
from sibon.tool.source import Found, SourceFile  # noqa: E402
from sibon.tool import stages  # noqa: E402
from sibon.tool.stages import check, deep_recursion, invariants, prove, run_contracts  # noqa: E402
from sibon.tool.surface.blocks import FunctionNode, parse  # noqa: E402
from sibon.tool.surface.link import load_imports  # noqa: E402
from sibon.tool.surface.inherit import classes_of  # noqa: E402
from sibon.tool.types.check import check_types  # noqa: E402
from sibon.tool.types.helpers import helpers  # noqa: E402
from sibon.tool.types.ty import is_value  # noqa: E402
from sibon.tool.vc import contracts, execute, module, state, verify  # noqa: E402
from sibon.tool.vc.parts import verify_all  # noqa: E402
from sibon.tool.vc.solver import query  # noqa: E402
from sibon.tool.vc.terms import FALSE, TRUE, Term, and_, not_  # noqa: E402
import families  # noqa: E402
import flow  # noqa: E402
import names  # noqa: E402
import programs  # noqa: E402
import views  # noqa: E402
from fuzz_types import change_arguments, change_pattern  # noqa: E402

GENERATORS = {"ownership": programs.program, "names": names.program, "flow": flow.program, "families": families.program,
              "views": views.one}
PROOFS = sorted((Path(__file__).parent / "proofs").glob("*.py"))
RUNS = 150
STEPS, FEW_STEPS = 1_000_000, 10_000            # of a run that should end, and of one that may not
type Function = FunctionNode

_COMPARISONS: tuple[type[ast.cmpop], ...] = (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq)
_ARITHMETIC: tuple[type[ast.operator], ...] = (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)


# --- changes ----------------------------------------------------------------------------------------------

class Mutator:
    """Changes one function in place. Most results are rejected by the checker or by the verifier."""

    def __init__(self, function: Function, rng: random.Random) -> None:
        self.function = function
        self.rng = rng

    def change(self) -> None:
        actions = (self.operator, self.operator, self.number, self.name, self.expression, self.delete, self.delete,
                   self.negate, self.move, self.repeat, self.claim, self.claim, self.arguments, self.arguments, self.pattern, self.leave, self.wrap, self.bounds, self.simplify, self.unbound, self.hide, self.hide)
        for _ in range(20):
            if self.rng.choice(actions)():
                return

    def nodes[T: ast.AST](self, *kinds: type[T]) -> list[T]:
        return [n for s in self.function.body for n in ast.walk(s) if isinstance(n, kinds)]

    def blocks(self) -> list[list[ast.stmt]]:
        found: list[list[ast.stmt]] = [self.function.body]
        for node in self.nodes(ast.stmt, ast.ExceptHandler, ast.match_case):
            for name in ("body", "orelse", "finalbody"):
                block: list[ast.stmt] | None = getattr(node, name, None)
                if block:
                    found.append(block)
        return found

    def pick[T](self, options: list[T]) -> T | None:
        return self.rng.choice(options) if options else None

    def operator(self) -> bool:
        node = self.pick([*self.nodes(ast.Compare), *self.nodes(ast.BinOp), *self.nodes(ast.AugAssign), *self.nodes(ast.BoolOp)])
        match node:
            case ast.Compare() if isinstance(node.ops[0], _COMPARISONS):
                node.ops[self.rng.randrange(len(node.ops))] = self.rng.choice(_COMPARISONS)()
            case ast.BinOp() | ast.AugAssign():
                node.op = self.rng.choice(_ARITHMETIC)()
            case ast.BoolOp():
                node.op = ast.Or() if isinstance(node.op, ast.And) else ast.And()
            case _:
                return False
        return True

    def number(self) -> bool:
        node = self.pick([n for n in self.nodes(ast.Constant) if type(n.value) is int])
        if node is None:
            return False
        assert isinstance(node.value, int)
        node.value = max(0, self.rng.choice((node.value + 1, node.value - 1, 0, 1, 2, node.value * 2)))
        return True

    def name(self) -> bool:
        names = [n for n in self.nodes(ast.Name) if isinstance(n.ctx, ast.Load)]
        node, other = self.pick(names), self.pick(names)
        if node is None or other is None or node.id == other.id:
            return False
        node.id = other.id
        return True

    def expression(self) -> bool:
        """Replace an operand by a copy of another expression of the function."""
        places: list[tuple[ast.AST, str, int | None]] = []
        for node in self.nodes(ast.expr, ast.stmt, ast.comprehension):
            for name, value in ast.iter_fields(node):
                if isinstance(value, ast.expr) and not isinstance(getattr(value, "ctx", None), ast.Store) and name not in ("func", "target", "annotation", "format_spec"):
                    places.append((node, name, None))
                elif name in ("args", "elts", "comparators", "values") and not isinstance(node, (ast.Lambda, ast.JoinedStr)):
                    parts: Any = value
                    places += [(node, name, i) for i, v in enumerate(parts) if isinstance(v, ast.expr)]
        place = self.pick(places)
        source = self.pick([n for n in self.nodes(ast.expr) if not isinstance(getattr(n, "ctx", None), ast.Store)
                            and not isinstance(n, (ast.Lambda, ast.FormattedValue))])
        if place is None or source is None:
            return False
        node, name, index = place
        new = copy.deepcopy(source)
        if index is None:
            setattr(node, name, new)
        else:
            getattr(node, name)[index] = new
        return True

    def delete(self) -> bool:
        block = self.pick([b for b in self.blocks() if len(b) > 1])
        if block is None:
            return False
        del block[self.rng.randrange(len(block))]
        return True

    def negate(self) -> bool:
        node: Any = self.pick([*self.nodes(ast.If), *self.nodes(ast.IfExp)])
        if node is None or (isinstance(node.test, ast.Name) and node.test.id == "SPEC"):
            return False
        node.test = ast.UnaryOp(ast.Not(), node.test)
        return True

    def move(self) -> bool:
        block = self.pick([b for b in self.blocks() if len(b) > 1])
        if block is None:
            return False
        i = self.rng.randrange(len(block) - 1)
        block[i], block[i + 1] = block[i + 1], block[i]
        return True

    def repeat(self) -> bool:
        block = self.pick(self.blocks())
        assert block is not None
        i = self.rng.randrange(len(block))
        block.insert(i, copy.deepcopy(block[i]))
        return True

    def integer(self) -> ast.expr:
        """An integer expression over names that occur in the function."""
        names = sorted({n.id for n in self.nodes(ast.Name)} - {"SPEC"} | {a.arg for a in self.function.args.args})
        if not names:
            return ast.Constant(self.rng.randrange(3))
        name = ast.Name(self.rng.choice(names), ast.Load())
        roll = self.rng.random()
        if roll < 0.4:
            return name
        if roll < 0.65:
            return ast.Call(ast.Name("len", ast.Load()), [name], [])
        if roll < 0.75:
            return ast.Subscript(name, ast.Constant(self.rng.randrange(2)), ast.Load())
        return ast.Constant(self.rng.randrange(3))

    def claim(self) -> bool:
        """Assert something. The verifier may believe it only where it holds."""
        test = ast.Compare(self.integer(), [self.rng.choice(_COMPARISONS)()], [self.integer()])
        block = self.pick(self.blocks())
        assert block is not None
        block.insert(self.rng.randrange(1, len(block) + 1), ast.Assert(test))
        return True

    def arguments(self) -> bool:
        change_arguments(ast.Module(self.function.body, []), self.rng)
        return bool(self.nodes(ast.Call))

    def pattern(self) -> bool:
        change_pattern(ast.Module(self.function.body, []), self.rng)
        return bool(self.nodes(ast.Match))

    def leave(self) -> bool:
        """Leave a loop or the function early."""
        block = self.pick(self.blocks())
        returned = self.pick(self.nodes(ast.Return))
        assert block is not None
        options: list[ast.stmt] = [ast.Break(), ast.Continue(), *([copy.deepcopy(returned)] if returned is not None else [])]
        test = ast.Compare(self.integer(), [self.rng.choice(_COMPARISONS)()], [self.integer()])
        block.insert(self.rng.randrange(1, len(block) + 1), ast.If(test, [self.rng.choice(options)], []))
        return True

    def wrap(self) -> bool:
        """Put a statement under a loop, a condition or a handler."""
        block = self.pick(self.blocks())
        assert block is not None
        i = self.rng.randrange(len(block))
        stmt = block[i]
        roll = self.rng.random()
        if roll < 0.4:
            source = ast.Call(ast.Name("range", ast.Load()), [self.integer()], [])
            block[i] = ast.For(ast.Name("_", ast.Store()), source, [stmt], [])
        elif roll < 0.7:
            error = self.rng.choice(("ZeroDivisionError", "IndexError", "ValueError"))
            block[i] = ast.Try([stmt], [ast.ExceptHandler(ast.Name(error, ast.Load()), None, [ast.Pass()])], [], [])
        else:
            block[i] = ast.If(ast.Compare(self.integer(), [ast.Lt()], [self.integer()]), [stmt], [])
        return True

    def simplify(self) -> bool:
        """Drop an operation and keep its left operand."""
        node = self.pick(self.nodes(ast.BinOp))
        if node is None:
            return False
        node.op, node.right = ast.Add(), ast.Constant(0)
        return True

    def hide(self) -> bool:
        """Give the variable of a comprehension or a lambda a name that already means something."""
        scope = self.pick(self.nodes(ast.GeneratorExp, ast.ListComp, ast.Lambda))
        if scope is None:
            return False
        bound = [n.arg if isinstance(n, ast.arg) else n.id for n in ast.walk(scope)
                 if isinstance(n, ast.arg) or isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)]
        other = self.pick(sorted({n.id for n in self.nodes(ast.Name)} | {a.arg for a in self.function.args.args}))
        old = self.pick(bound)
        if old is None or other is None or other in ("SPEC", old):
            return False
        for node in ast.walk(scope):
            if isinstance(node, ast.Name) and node.id == old:
                node.id = other
            elif isinstance(node, ast.arg) and node.arg == old:
                node.arg = other
        return True

    def unbound(self) -> bool:
        """`all(P for x in xs)` as `forall(int, lambda x: implies(x in xs, P))`, and `any` as `exists`."""
        found = [(n, n.args[0].generators[0], n.args[0].elt) for n in self.nodes(ast.Call)
                 if isinstance(n.func, ast.Name) and n.func.id in ("all", "any") and len(n.args) == 1 and isinstance(n.args[0], ast.GeneratorExp)]
        plain = [(n, g.target.id, g.iter, elt) for n, g, elt in found
                 if len(cast(ast.GeneratorExp, n.args[0]).generators) == 1 and not g.ifs and isinstance(g.target, ast.Name)]
        chosen = self.pick(plain)
        if chosen is None:
            return False
        call, name, source, claim = chosen
        inside = ast.Compare(ast.Name(name, ast.Load()), [ast.In()], [source])
        every = isinstance(call.func, ast.Name) and call.func.id == "all"
        body = ast.Call(ast.Name("implies", ast.Load()), [inside, claim], []) if every else ast.BoolOp(ast.And(), [inside, claim])
        call.func = ast.Name("forall" if every else "exists", ast.Load())
        call.args = [ast.Name("int", ast.Load()), ast.Lambda(ast.arguments([], [ast.arg(name)], None, [], [], None, []), body)]
        return True

    def bounds(self) -> bool:
        node = self.pick([n for n in self.nodes(ast.Subscript) if not isinstance(n.slice, ast.Slice)])
        sliced = self.pick(self.nodes(ast.Slice))
        if sliced is not None and self.rng.random() < 0.5:
            sliced.lower, sliced.upper = sliced.upper, sliced.lower
        elif node is not None:
            node.slice = ast.BinOp(node.slice, self.rng.choice((ast.Add(), ast.Sub())), ast.Constant(1))
        else:
            return False
        return True


# --- one program --------------------------------------------------------------------------------------------

class Timeout(BaseException):
    """The function takes too long. No handler of the program can catch this."""


@contextmanager
def limit(seconds: float) -> Generator[None]:
    """Of processor time: a busy machine can stop a process for longer than any function needs."""
    def stop(*_: object) -> None:
        raise Timeout
    signal.signal(signal.SIGVTALRM, stop)
    signal.setitimer(signal.ITIMER_VIRTUAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def functions_of(tree: ast.Module) -> list[tuple[str, Function]]:
    """The functions and the methods, except the ones that a host implements."""
    found: list[tuple[str, Function]] = [(n.name, n) for n in tree.body if isinstance(n, FUNCTIONS)]
    return found + [(f"{c.name}.{n.name}", n) for c in tree.body if isinstance(c, ast.ClassDef)
                    if not any(isinstance(b, ast.Name) and b.id == "Protocol" for b in c.bases) for n in c.body if isinstance(n, FUNCTIONS)]


def mutant(rng: random.Random) -> tuple[str, str]:
    """The name of the changed function and the text of the module."""
    tree = ast.parse(rng.choice(PROOFS).read_text())
    name, function = rng.choice(functions_of(tree))
    for _ in range(rng.choice((1, 1, 2, 3))):
        Mutator(function, rng).change()
    names = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)} & {"forall", "exists", "implies"}
    imported = {a.name for n in tree.body if isinstance(n, ast.ImportFrom) for a in n.names}
    if names - imported:
        place = max(i for i, n in enumerate(tree.body) if isinstance(n, ast.ImportFrom)) + 1
        tree.body.insert(place, ast.ImportFrom("sibon", [ast.alias(n) for n in sorted(names - imported)], 0))
    # Every class that inherits the method has a copy, and one that overrides it has its contract.
    heirs = [f"{c.node.name}.{function.name}" for b in classes_of(tree)[0].values() if b.methods.get(function.name) is function for c in b.family]
    return rng.choice(heirs or [name]), "# sibon: 2027\n" + ast.unparse(ast.fix_missing_locations(tree)) + "\n"


def generated(kind: str, rng: random.Random) -> tuple[str, str]:
    """A function of a program without contracts."""
    for _ in range(100):
        text = GENERATORS[kind](rng)
        if check(SourceFile("program.py", text)):
            continue
        if kind != "views":
            return rng.choice(functions_of(ast.parse(text)))[0], text
        if (claimed := views.claim(text, rng)) is not None:
            return "claimed", claimed
    return "", ""


def trusting(name: str, text: str, rng: random.Random) -> str:
    """The program with some of the functions that `name` calls marked as trusted. Empty: it calls none that can be."""
    typed = check_types(SourceFile("program.py", text))
    tree = typed.tree
    found = [fn for n in sorted(typed.calls.get(name, set()) - {name}) if (fn := typed.module.functions.get(n)) is not None
             and not fn.lemma and all(is_value(t) for t in (*(p.ty for p in fn.params), fn.result))]
    if not found:
        return ""
    for fn in rng.sample(found, rng.randint(1, len(found))):
        fn.node.decorator_list.append(ast.Name("trusted", ast.Load()))
    tree.body.insert(int(ast.get_docstring(tree) is not None), ast.ImportFrom("sibon", [ast.alias("trusted")], 0))
    return "# sibon: 2027\n" + ast.unparse(ast.fix_missing_locations(tree)) + "\n"


def bare(name: str, text: str) -> str:
    """The program without what `name` ensures and without the clauses of its loops."""
    tree = ast.parse(text)
    gone = {"ensures", "invariant", "decreases"}
    for block in [n for n in ast.walk(dict(functions_of(tree))[name]) if isinstance(n, ast.If) and ast.unparse(n.test) == "SPEC"]:
        block.body = [s for s in block.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
                                                    and isinstance(s.value.func, ast.Name) and s.value.func.id in gone)] or [ast.Pass()]
    return "# sibon: 2027\n" + ast.unparse(tree) + "\n"


def verdict(name: str, text: str) -> tuple[str, list[Claim], set[int], tuple[str, ...]]:
    """What the verifier says about the function and everything that its proof relies on, the goals of the function with the
    positions of the open ones, and the helpers that are a part of it."""
    src = SourceFile("program.py", text)
    if check(src):
        return "rejected", [], set(), ()
    with deep_recursion():
        typed = check_types(src)
        reports = verify_all(src, typed, {name} | module.Context(src, typed).reached(name))
        own = next(r for r in reports if r.function == name)
        context = module.Context(src, typed, parts={name: frozenset(own.parts)}, broken={name: own.broken})
        goals = verify.obligations(context, {name})[0].goals
    if any(r.verdict == "unsupported" for r in reports):
        return "unsupported", [], set(), ()
    if own.part_of:                                             # alone it can do what its callers put right
        return "part", [], set(), ()
    claims = [Claim(g.kind, g.span, g.text) for g in goals]
    if all(r.verdict in verify.ACCEPTED and not r.assumed for r in reports):
        return "proved", claims, set(), own.parts
    names = verify.goal_names(goals)
    # A run does not show that the operands of a builtin method overlap, and the goals after that rely on it.
    hidden = any(o.goal.kind == "disjoint" and o.goal.text.partition("(")[0] not in typed.module.functions for o in own.open)
    # The definition of a recursive function that does not end can be a contradiction, such as f(0) == f(0) + 1.
    endless = bool(recursive_callees(typed, name)) and any(o.goal.kind == "termination" for o in own.open)
    usable = own.verdict in ("unproved", "unknown") and not own.assumed and not hidden and not endless \
        and all(r.verdict in verify.ACCEPTED for r in reports if r is not own)
    return "unproved" if usable else "assumed", claims, {names.index(o.name) for o in own.open}, own.parts


def queries(src: SourceFile, name: str | None = None) -> dict[str, list[list[str]]]:
    """The lines of what the solver is asked about each function, or about one of them without a look at the others.

    They are sorted, since the order of some axioms is that in which a module needs them.
    """
    with deep_recursion():
        context = module.Context(src, check_types(src))
        return {o.function: [sorted(query(context.theory, g.facts, g.claim, o.axioms).splitlines()) for g in o.goals]
                for o in verify.obligations(context, None if name is None else {name})}


def false_claim(name: str, text: str, rng: random.Random, claims: Sequence[Claim] = (),
                open_: frozenset[int] | set[int] = frozenset(), found: tuple[Found, ...] = (), parts: tuple[str, ...] = ()) -> tuple[str | None, int]:
    """Run the function on random arguments. The first thing that is wrong, and the number of runs.

    If some goals are open, a run may fail, but the first thing that goes wrong must break one of those. In a recursive
    function that can happen in an inner call, which only a run of its own shows. It can also be a `forall` that Python cannot decide.
    `found`: invariants that are not in the source and that all objects satisfy. `parts`: the helpers that are a part of the function.
    """
    src = load_imports(SourceFile("program.py", text, found))[0]
    typed = check_types(src)
    program = Program(src, name, recursive_callees(typed, name), escapes={n: fn.escapes for n, fn in typed.module.written.items()},
                      helpers=helpers(typed), parts=parts, passed=typed.passed)
    constants = [n.value for n in ast.walk(typed.tree) if isinstance(n, ast.Constant)]
    values = Values([c for c in constants if type(c) is int], [c for c in constants if isinstance(c, str)])
    inner: list[list[Any]] = []
    program.monitor.inner = inner
    runs = endless = 0

    def first(args: Sequence[Any]) -> Failure | None:
        return next(iter(program.run(args, FEW_STEPS if open_ else STEPS)), None)

    induction = typed.module.everything[name].lemma           # its proof uses the lemma, so an open goal can break any other

    def expected(failure: Failure | None) -> bool:
        return failure is None or bool(open_ and (induction or program.monitor.undecided or open_ & set(failure.broken(claims))))

    for _ in range(RUNS * 3):
        args = [values.random(h, rng) for h in program.watching.hints]
        inner.clear()
        failures: list[str] = []
        try:
            with limit(1):
                failure = first(args)
                if failure is not None and not expected(failure) \
                        and not (open_ and any(f is not None and expected(f) for f in map(first, inner[::-1]))):
                    failures = [f"{failure.what} ({failure.claims[0].kind}, line {failure.claims[0].span.line})"]
        except Skipped:
            continue
        except (OutOfSteps, Timeout) as error:
            endless += 1
            if open_ and endless > 5:
                break
            # too large for this machine, or perhaps only slow
            if open_ or error.__cause__ is not None or _largest(args) > 6 or _objects(args) > 12:
                continue
            failures = ["does not end"]
        runs += 1
        if failures:
            return f"{program.watching.shown(args)}: {failures[0]}", runs
        if runs == RUNS:
            break
    return None, runs


def _largest(value: Any) -> int:
    if isinstance(value, (list, tuple)):
        return max((_largest(v) for v in cast(Sequence[Any], value)), default=0)
    return abs(value) if isinstance(value, int) else 0


def _objects(value: Any) -> int:
    """How many objects with fields a value has inside."""
    if isinstance(value, (list, tuple)):
        return sum(map(_objects, cast(Sequence[Any], value)))
    return 1 + sum(_objects(getattr(value, f.name)) for f in dataclasses.fields(value)) if dataclasses.is_dataclass(value) else 0


def attempt(kind: str | None, trust: bool, infer: bool, seed: int) -> tuple[str, int, str]:
    rng = random.Random(seed)
    name, text = mutant(rng) if kind is None else generated(kind, rng)
    if name and trust:
        text = trusting(name, text, rng) if not check(SourceFile("program.py", text)) else ""
    if not name or not text:
        return "rejected", 0, ""
    if infer:
        if any(d.code == "X001" for d in check(SourceFile("program.py", text), syntax_only=True)):
            return "rejected", 0, ""
        if name not in dict(functions_of(ast.parse(text))):         # inherited
            return "rejected", 0, ""
        text = bare(name, text)
    try:
        outcome, claims, open_, parts = verdict(name, text)
        inferred = infer and outcome == "unproved" and any(r.inferred and not r.open for r in prove(SourceFile("program.py", text), [name]))
        if inferred:
            outcome, open_ = "proved", set[int]()
    except Exception as error:
        return "crashed", 0, f"seed {seed}: the verifier fails: {error!r}\n{_text_of(name, text)}\n"
    if outcome not in ("proved", "unproved") or outcome == "unproved" and not open_:
        return outcome, 0, ""
    src = SourceFile("program.py", text)
    if queries(src, name)[name] != queries(src)[name]:
        return "failures", 0, f"seed {seed}: what is asked about {name} depends on the other functions\n{text}\n"
    wrong, runs = false_claim(name, text, rng, claims, open_, parts=parts)
    if wrong is not None:
        return "failures", runs, f"seed {seed}: {wrong}\n{_text_of(name, text)}\n"
    return outcome if outcome == "unproved" else "hardly_run" if runs < 10 else "inferred" if inferred else "accepted", runs, ""


def attempt_objects(seed: int) -> tuple[str, int, str]:
    """Change a class that needs invariants that are not in the source. No calls may lead to an object with which a proved function fails."""
    rng = random.Random(seed)
    text = next(p for p in PROOFS if p.stem == "stores").read_text()
    tree = ast.parse(text)
    chosen = rng.choice([fn for _, fn in functions_of(tree)])
    for _ in range(rng.choice((1, 1, 2, 3))):
        Mutator(chosen, rng).change()
    text = f"# sibon: 2027\n{ast.unparse(ast.fix_missing_locations(tree))}\n"
    src = SourceFile("stores.py", text)
    try:
        if check(src):
            return "rejected", 0, ""
        found = invariants(src)
        proved = {r.function for r in prove(src) if r.verdict == "proved"}
    except Exception as error:
        return "crashed", 0, f"seed {seed}: the verifier fails: {error!r}\n{text}\n"
    if not found:
        return "unproved", 0, ""
    outcomes = run_contracts(src, proved)
    wrong = [f"{name}: {example.call}: {example.what}" for name, o in outcomes.items() for _, example in o.failures if example.reached]
    runs = sum(o.runs or 0 for o in outcomes.values())
    return ("failures", runs, f"seed {seed}: {wrong[0]}\n{text}\n") if wrong else ("accepted", runs, "")


def _text_of(name: str, text: str) -> str:
    found = dict(functions_of(parse(SourceFile("program.py", text)))).get(name)
    return ast.unparse(found) if found is not None else text


# --- defects ---------------------------------------------------------------------------------------------------

def _always(*_: object) -> Term:
    return TRUE


def _nothing(*_: object) -> None:
    pass


def _defects() -> dict[str, Callable[[], None]]:
    """Mistakes that a verifier can contain, each as a change to this one."""
    executor: Any = execute.Executor
    context: Any = module.Context
    code: Any = execute
    original_assigned = state.assigned
    original_succeeds = executor.succeeds
    original_call = executor.call
    original_condition = context.raise_condition

    def _only_temporaries(block: Any) -> set[str]:
        return {n for n in original_assigned(block) if n.startswith("%")}

    def loops_change_nothing() -> None:
        code.assigned = _only_temporaries

    def no_index_check(missing: str = "IndexError") -> None:
        def succeeds(self: Any, holds: Any, error: str, *rest: Any) -> None:
            original_succeeds(self, TRUE if error == missing else holds, error, *rest)
        executor.succeeds = succeeds

    def no_key_check() -> None:
        no_index_check("KeyError")

    def no_termination() -> None:
        code.lexicographic = _always

    def procedures_change_nothing() -> None:
        def call(self: Any, *args: Any, **options: Any) -> Any:
            update, self.update = self.update, _nothing
            try:
                return original_call(self, *args, **options)
            finally:
                self.update = update
        executor.call = call

    def first_exception_wins() -> None:
        def raised(self: Any, name: str, given: Any, *rest: Any) -> None:
            conditions: list[Any] = []

            def exclusive(module_: Any, runner: Any, callee: str, clause: Any, values: Any) -> Any:
                condition = original_condition(module_, runner, callee, clause, values)
                conditions.append(condition)
                return and_((condition, *(not_(c) for c in conditions[:-1])))
            context.raise_condition = exclusive
            try:
                original_raised(self, name, given, *rest)
            finally:
                context.raise_condition = original_condition
        original_raised = executor.raised
        executor.raised = raised

    def finally_runs_once() -> None:
        original = executor.try_statement

        def try_statement(self: Any, stmt: Any) -> None:
            with self.sink() as exits:
                original(self, dataclasses.replace(stmt, final=()))
            self.sinks[-1].extend(exits)
            if self.reachable:
                self.block(stmt.final)
        executor.try_statement = try_statement

    def trusted_bodies_are_known() -> None:
        original = context._definition

        def definition(self: Any, fn: Any, *rest: Any) -> Any:
            return original(self, dataclasses.replace(fn, trusted=False), *rest)
        context._definition = definition

    def callee_never_raises() -> None:
        def raise_condition(self: Any, runner: Any, name: str, clause: Any, given: Any) -> Any:
            return original_condition(self, runner, name, clause, given) if name == runner.function else FALSE
        context.raise_condition = raise_condition

    def facts_of_other_functions() -> None:
        def restart(self: Any) -> None:
            self.counter = 0
        context.restart = restart

    def rounds_share_variables() -> None:
        def lasting(self: Any, facts: Any, known: Any, before: int, *own: Any) -> Any:
            return original_lasting(self, facts, known, sys.maxsize, *own)
        original_lasting = executor.lasting
        executor.lasting = lasting

    def names_keep_old_values() -> None:
        def statement(self: Any, stmt: Any) -> None:
            if not isinstance(stmt, ir.Again):
                original_statement(self, stmt)
        original_statement = executor._statement
        executor._statement = statement

    def methods_keep_invariants() -> None:
        path = next(p for p in PROOFS if p.stem == "stores")
        known = {f.claim for f in invariants(SourceFile(str(path), path.read_text()))}

        def screened(src: SourceFile, typed: Any, guessed: Sequence[Found]) -> list[Found]:
            return [g for g in guessed if g.claim in known]

        def evidence(context: Any, only: Any, *rest: Any) -> Any:
            found = original_evidence(context, only, *rest)
            return found if only is not None else {key: (goal, used or frozenset()) for key, (goal, used) in found.items()}

        def unproved(context: Any, only: Any, wanted: Any) -> Any:
            return original_unproved(context, only, wanted) if only is not None else set[tuple[str, str]]()
        original_evidence, original_unproved = verify.evidence, verify.unproved
        setattr(stages, "screened", screened)
        setattr(stages, "_all_kept", lambda _: True)
        setattr(stages, "evidence", evidence)
        setattr(stages, "unproved", unproved)

    def broken_invariants_are_known() -> None:
        def of_type(self: Any, value: Any, inside: Any = (), before: Any = None, broken: Any = ()) -> Any:
            return original_of_type(self, value, inside, before)
        original_of_type = contracts.Refinements.of_type
        setattr(contracts.Refinements, "of_type", of_type)

    return {f.__name__: f for f in (loops_change_nothing, no_index_check, no_key_check, no_termination,
                                    procedures_change_nothing, first_exception_wins, finally_runs_once,
                                    trusted_bodies_are_known, callee_never_raises, facts_of_other_functions,
                                    rounds_share_variables, names_keep_old_values, methods_keep_invariants,
                                    broken_invariants_are_known)}


DEFECTS = _defects()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--at-least", type=int, default=0, metavar="N", help="go on after that time until N programs were accepted")
    parser.add_argument("--programs", type=int, default=10**9)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--generate", choices=GENERATORS)
    parser.add_argument("--trust", action="store_true")
    parser.add_argument("--infer", action="store_true")
    parser.add_argument("--deep", action="store_true", help="look at the bodies of all called functions, as the second attempt of a proof does")
    parser.add_argument("--objects", action="store_true", help="change classes that need invariants which are not in the source")
    parser.add_argument("--defect", choices=DEFECTS)
    parser.add_argument("--module", choices=[p.stem for p in PROOFS], help="change only programs from this file in proofs/")
    options = parser.parse_args()
    if options.trust and options.generate not in (None, "flow"):
        parser.error(f"--trust needs calls that pass values: there are none with --generate {options.generate}")
    if options.deep:
        deep = partial(module.Context, deep=True)
        for user in (module, verify):
            setattr(user, "Context", deep)
    if options.defect:
        DEFECTS[options.defect]()
    if options.module:
        PROOFS[:] = [p for p in PROOFS if p.stem == options.module]
    sys.set_int_max_str_digits(0)
    end = time.monotonic() + options.seconds
    counts: Counter[str] = Counter(programs=0, accepted=0, runs=0, failures=0, crashed=0)
    seeds = range(options.seed * 10**9, options.seed * 10**9 + options.programs)
    context = multiprocessing.get_context("fork")
    trying = attempt_objects if options.objects else partial(attempt, options.generate, options.trust, options.infer)
    with context.Pool(max(1, (os.cpu_count() or 2) // 2)) as pool:
        for outcome, runs, message in pool.imap_unordered(trying, seeds, chunksize=1 if options.objects else 4):
            counts["programs"] += 1
            counts[outcome] += 1
            counts["runs"] += runs
            if message and counts["failures"] + counts["crashed"] <= 20:
                print(message)
            if time.monotonic() > end and counts["accepted"] >= options.at_least or (options.defect and counts["failures"]):
                pool.terminate()
                break
    print(", ".join(f"{k}: {v}" for k, v in counts.items()))
    return int(bool(counts["failures"] or counts["crashed"]))


if __name__ == "__main__":
    sys.exit(main())
