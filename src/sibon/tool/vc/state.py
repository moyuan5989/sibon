"""The state of symbolic execution, and what follows from its facts by syntax alone."""
from __future__ import annotations

import ast
from collections.abc import Collection, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from itertools import takewhile

from sibon.tool.bir import ir
from sibon.tool.source import Span
from sibon.tool.vc.terms import FALSE, INT, TRUE, Term, and_, conjuncts, not_, value_of
from sibon.tool.vc.values import Binding, Val


@dataclass(frozen=True, slots=True)
class State:
    """`path` holds the conditions of the branches taken since the execution started; `facts` everything known."""
    env: Mapping[str, Binding]
    facts: tuple[Term, ...] = ()
    path: tuple[Term, ...] = ()

    def bind(self, name: str, value: Binding) -> State:
        return replace(self, env={**self.env, name: value})

    def knowing(self, *facts: Term) -> State:
        return replace(self, facts=tuple(dict.fromkeys((*self.facts, *(c for f in facts for c in conjuncts(f) if c != TRUE)))))

    def branch(self, condition: Term) -> State | None:
        """The state in which `condition` holds, or None if that is impossible by syntax alone.

        Of a condition and its negation, at least one gives a state, even if the facts contradict each other.
        """
        if condition == FALSE or (not_(condition) in self.facts and condition not in (TRUE, *self.facts)):
            return None
        return replace(self.knowing(condition), path=(*self.path, condition))

    def without(self, names: Iterable[str]) -> State:
        gone = set(names)
        return replace(self, env={n: v for n, v in self.env.items() if n not in gone})


@dataclass(frozen=True, slots=True)
class Exit:
    """A way out of a block other than its end."""
    kind: str                           # "return", "raise", "break" or "continue"
    state: State
    value: Val | None = None            # what is returned or raised
    exception: str = ""


@dataclass(frozen=True, slots=True)
class Known:
    """Where a fact comes from. `kind`: "requires", "invariant", "if", "else", "assume", "call", or the kind of a goal."""
    span: Span
    text: str
    kind: str
    goal: int | None = None             # its number among the goals of the function, if it is one


class Order:
    """The order between integer terms that the facts of a state state directly."""

    def __init__(self, facts: Sequence[Term]) -> None:
        self.above: dict[Term, list[Term]] = {}
        self.below: dict[Term, list[Term]] = {}
        for fact in facts:
            if fact.kind != "app" or len(fact.args) != 2 or fact.args[0].sort != INT:
                continue
            a, b = fact.args
            if fact.op in ("<=", "<", "="):
                self._edge(a, b)
            if fact.op == "<" and b.op == "+" and value_of(b.args[1]) == 1:
                self._edge(a, b.args[0])
            if fact.op == "=":
                self._edge(b, a)

    def _edge(self, low: Term, high: Term) -> None:
        self.above.setdefault(low, []).append(high)
        self.below.setdefault(high, []).append(low)

    def nonnegative(self, term: Term) -> bool:
        seen: set[Term] = set()
        stack = [term]
        while stack:
            t = stack.pop()
            if t in seen:
                continue
            seen.add(t)
            value = value_of(t)
            if (value is not None and value >= 0) or t.op.startswith("len."):
                return True
            if t.op in ("+", "*") and all(self._simple(a) for a in t.args):
                return True
            if t.op == "mod" or t.op == "div" and self.nonnegative(t.args[0]) or t.op == "floormod" and self.nonnegative(t.args[1]):
                return True                                     # `mod` and `div` are used for positive divisors only
            if t.op == "-" and len(t.args) == 2 and self._reaches(t.args[1], t.args[0]):
                return True
            stack.extend(self.below.get(t, ()))
        return False

    def _simple(self, term: Term) -> bool:
        value = value_of(term)
        if value is not None:
            return value >= 0
        return term.op.startswith("len.") or any((value_of(b) or 0) >= 0 and value_of(b) is not None
                                                 for b in self.below.get(term, ()))

    def at_most(self, low: Term, high: Term) -> bool:
        return self._reaches(low, high) or value_of(low) == 0 and self.nonnegative(high)

    def _reaches(self, low: Term, high: Term) -> bool:
        seen: set[Term] = set()
        stack = [low]
        while stack:
            t = stack.pop()
            if t == high:
                return True
            if t not in seen:
                seen.add(t)
                stack.extend(self.above.get(t, ()))
        return False


def path_condition(state: State) -> Term:
    return and_(state.path)


# --- what a block can change -----------------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Write:
    """A variable that gets another value. `field`: in an object, only this field. `call`: only what a function does to its parameter.
    `inside`: only an element of the collection that the variable or the field holds; a dictionary can get a new key.
    `heap`: only by a function of `heapq`, for which the variable or the field is the heap.
    """
    name: str
    field: str | None = None
    call: tuple[str, int] | None = None
    inside: bool = False
    heap: bool = False
    within: ir.Place | None = None      # a place that is there before and after, and outside of which nothing changes


def assigned(block: ir.Block) -> set[str]:
    """The variables that executing a block can change."""
    return {w.name for w in writes(block)}


def writes(block: ir.Block) -> Iterator[Write]:
    """Everything that executing a block can change. Views only read, so every change names the variable that owns the value."""
    for stmt in block:
        match stmt:
            case ir.Let(target, value):
                if target is not None:
                    yield Write(target)
                yield from _changed(value)
            case ir.Unpack(targets):
                yield from map(Write, bound(targets))
            case ir.Again(name):
                yield Write(name)
            case ir.Store(place):
                yield replace(_write(place), within=_holder(place))
            case ir.Swap(first, second):
                yield from (replace(_write(p), within=_holder(p)) for p in (first, second))
            case ir.If(_, then, orelse):
                yield from writes((*then, *orelse))
            case ir.While(test, _, ghost, body):
                yield from writes((*test, *body))
                yield from map(Write, proof_names(ghost))
            case ir.For(target, _, ghost, body):
                yield from writes(body)
                yield from map(Write, bound(target) | proof_names(ghost) | ({stmt.element.at} if stmt.element is not None else set()))
            case ir.Match(_, cases):
                for case in cases:
                    yield from map(Write, captured(case.pattern))
                    yield from writes((*case.test, *case.body))
            case ir.Try(body, handlers, orelse, final):
                yield from writes((*body, *orelse, *final))
                for handler in handlers:
                    if handler.name is not None:
                        yield Write(handler.name)
                    yield from writes(handler.body)
            case ir.Ghost():
                yield from map(Write, proof_names(stmt))
            case _:
                pass


def repeating(loop: ir.While | ir.For) -> ir.While | ir.For:
    """The loop without the branches that always leave it. What they change is not seen by another round."""
    return replace(loop, body=_staying(loop.body))


def _staying(block: ir.Block) -> ir.Block:
    if _leaves(block):
        return ()
    found: list[ir.Statement] = []
    for stmt in block:
        match stmt:
            case ir.If(_, then, orelse):
                found.append(replace(stmt, then=_staying(then), orelse=_staying(orelse)))
            case ir.Match(_, cases):
                found.append(replace(stmt, cases=tuple(replace(c, body=_staying(c.body)) for c in cases)))
            case _:                                     # also a `try`, which can catch what is raised in it
                found.append(stmt)
    return tuple(found)


def _leaves(block: ir.Block) -> bool:
    """Whether no execution of the block is followed by another round of the loop around it."""
    for stmt in block:
        match stmt:
            case ir.Return() | ir.Raise() | ir.Break():
                return True
            case ir.If(_, then, orelse) if _leaves(then) and _leaves(orelse):
                return True
            case _ if _continues((stmt,)):
                return False
            case _:
                pass
    return False


def _continues(block: ir.Block) -> bool:
    """Whether the block has a `continue` for the loop around it."""
    for stmt in block:
        match stmt:
            case ir.Continue():
                return True
            case ir.If(_, then, orelse):
                inner = [then, orelse]
            case ir.Match(_, cases):
                inner = [c.body for c in cases]
            case ir.Try(body, handlers, orelse, final):
                inner = [body, orelse, final, *(h.body for h in handlers)]
            case _:
                continue
        if any(map(_continues, inner)):
            return True
    return False


def _write(place: ir.Place, call: tuple[str, int] | None = None) -> Write:
    first = place.path[0] if place.path else None
    within = place.path[isinstance(first, ir.Field):]
    inside = bool(within) and isinstance(within[0], ir.At) and not place.open
    return Write(place.root, first.name, inside=inside, within=place) if isinstance(first, ir.Field) else \
        Write(place.root, call=call if first is None else None, inside=inside, within=place)


def _holder(place: ir.Place) -> ir.Place:
    """The object that holds a place. An assignment can make a new entry of a dictionary."""
    return replace(place, path=place.path[:-1])


def common_place(own: Sequence[Write], changed: Collection[str]) -> tuple[ir.Projection, ...]:
    """The path to the part of a variable in which all changes of a loop are. `changed`: what the loop changes."""
    paths: list[tuple[ir.Projection, ...]] = []
    for write in own:
        if write.within is None or write.within.open:
            return ()
        steps = takewhile(lambda p: not (isinstance(p, ir.At) and not _is_fixed(p.index, changed)), write.within.path)
        paths.append(tuple(steps))
    return tuple(steps[0] for steps in takewhile(lambda steps: len({*steps}) == 1, zip(*paths, strict=False)))


def _is_fixed(index: ir.Arg | None, changed: Collection[str]) -> bool:
    return isinstance(index, (ir.Const, ir.Global)) or isinstance(index, ir.Use) and index.place.root not in changed


def _changed(value: ir.Value) -> Iterator[Write]:
    match value:
        case ir.Op(name, args):
            for place in (a.place for a in args if isinstance(a, ir.Use) and a.mode == "mut"):
                whole = not place.path or len(place.path) == 1 and isinstance(place.path[0], ir.Field)
                yield replace(_write(place), heap=whole and name.startswith("list.%heap"))
        case ir.Call(function, args):
            yield from (_write(a.place, (function, i)) for i, a in enumerate(args) if isinstance(a, ir.Use) and a.mode == "mut")
        case ir.Gather(children):
            for child in children:
                yield from _changed(child.call)
        case _:
            pass


def proof_names(ghost: ir.Ghost | None) -> set[str]:
    if ghost is None:
        return set()
    names = dict(ghost.names)
    return {names[n.id] for s in ghost.statements for n in ast.walk(s)
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store) and n.id in names}


def bound(target: ir.Target) -> set[str]:
    match target:
        case None:
            return set()
        case ir.Bind(name):
            return {name}
        case _:
            return {n for part in target for n in bound(part)}


def captured(pattern: ir.Pattern) -> set[str]:
    match pattern:
        case ir.BindPattern(target, inner):
            return {target.name} | captured(inner)
        case ir.TuplePattern(parts) | ir.OrPattern(parts):
            return {n for p in parts for n in captured(p)}
        case ir.ClassPattern(_, fields, whole):
            return captured(whole) | {n for _, p in fields for n in captured(p)}
        case _:
            return set()
