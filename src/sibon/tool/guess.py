"""Guesses of invariants and postconditions, from the text of a function.

Nothing here has to be right: `suggest` keeps only what the verifier proves. A guess is an expression in the source
language. It repeats what a loop or a function does, or adapts a clause that is already there.
"""
from __future__ import annotations

import ast
from collections.abc import Iterator, Mapping, Sequence
from copy import deepcopy
from dataclasses import dataclass, field
from typing import Any

from sibon.tool.surface.blocks import FunctionNode, is_spec_block
from sibon.tool.types.ty import BOOL, INT, STR, Cap, DictOf, ListOf, Record, SeqView, SetOf, TupleFix, TupleOf, Ty

type Loop = ast.For | ast.While
SOME = 6                                        # variables of one kind that are compared with each other
LONG = 100                                      # nodes in an expression that a guess can repeat


def tidy(text: str) -> str:
    """Without the second pair of parentheses that `ast.unparse` puts around a generator expression."""
    raw = bytearray(text.encode())
    extra: list[int] = []
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.Call) and len(node.args) == 1 and isinstance(only := node.args[0], ast.GeneratorExp) \
                and node.end_col_offset != only.end_col_offset and only.end_col_offset is not None:
            extra += [only.col_offset, only.end_col_offset - 1]
    for at in sorted(extra, reverse=True):
        del raw[at]
    return raw.decode()


def parsed(text: str) -> ast.expr:
    return ast.parse(text, mode="eval").body


def replaced(node: ast.expr, changes: Mapping[str, ast.expr]) -> ast.expr:
    """The expression with others in the place of the ones whose text is a key."""
    class Replace(ast.NodeTransformer):
        def visit(self, node: ast.AST) -> Any:
            if isinstance(node, ast.expr) and (new := changes.get(ast.unparse(node))) is not None:
                return deepcopy(new)
            return self.generic_visit(node)
    done: ast.expr = Replace().visit(deepcopy(node))
    return done


def simplified(node: ast.expr) -> ast.expr:
    """Without the parts of a condition that are decided because the result is known to be `None` or a `bool`."""
    match node:
        case ast.Compare(ast.Constant(None), [ast.Is()], [ast.Constant(None)]):
            return ast.Constant(True)
        case ast.Compare(ast.Constant(None), [ast.IsNot()], [ast.Constant(None)]):
            return ast.Constant(False)
        case ast.Compare(ast.Constant(bool() as known), [ast.Eq()], [other]):
            return other if known else ast.UnaryOp(ast.Not(), other)
        case ast.BoolOp(op, values):
            parts = [simplified(v) for v in values]
            deciding = isinstance(op, ast.Or)
            if any(isinstance(p, ast.Constant) and p.value is deciding for p in parts):
                return ast.Constant(deciding)
            left = [p for p in parts if not isinstance(p, ast.Constant)]
            return ast.BoolOp(op, left) if len(left) > 1 else left[0] if left else ast.Constant(not deciding)
        case _:
            return node


def projected(node: ast.expr) -> ast.expr:
    """With `x` in the place of `(x, y)[0]`."""
    class Project(ast.NodeTransformer):
        def visit_Subscript(self, node: ast.Subscript) -> ast.expr:
            self.generic_visit(node)
            match node:
                case ast.Subscript(ast.Tuple(parts), ast.Constant(int() as at)) if 0 <= at < len(parts) and not any(isinstance(p, ast.Starred) for p in parts):
                    return parts[at]
                case _:
                    return node
    done: ast.expr = Project().visit(node)
    return done


def names(node: ast.AST) -> set[str]:
    return {n.id for n in ast.walk(node) if isinstance(n, ast.Name)}


def conjuncts(node: ast.expr) -> list[ast.expr]:
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        return [c for v in node.values for c in conjuncts(v)]
    return [node]


def clauses(node: ast.FunctionDef | ast.AsyncFunctionDef | Loop, name: str) -> list[ast.expr]:
    """The arguments of the clauses of one kind in the contract of a function or at the head of a loop."""
    return [s.value.args[0] for block in node.body if is_spec_block(block) for s in block.body
            if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call) and s.value.args
            and isinstance(s.value.func, ast.Name) and s.value.func.id == name]


def promises(fn: FunctionNode) -> list[tuple[str | None, ast.expr]]:
    """What a function ensures, in parts, each with the name that it gives the result."""
    found: list[tuple[str | None, ast.expr]] = []
    for clause in clauses(fn, "ensures"):
        if isinstance(clause, ast.Lambda) and (args := clause.args.posonlyargs + clause.args.args):
            found += [(args[0].arg, part) for part in conjuncts(clause.body)]
        else:
            found += [(None, part) for part in conjuncts(clause)]
    return found


def executable(body: Sequence[ast.stmt]) -> list[ast.stmt]:
    return [s for s in body if not is_spec_block(s) and not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))]


def negated(test: ast.expr) -> ast.expr:
    return test.operand if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not) else ast.UnaryOp(ast.Not(), test)


def both(tests: Sequence[ast.expr]) -> str:
    return "".join(f" if {ast.unparse(t)}" for t in tests)


def root(node: ast.expr) -> str | None:
    while isinstance(node, (ast.Attribute, ast.Subscript)):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


def is_mutable(ty: Ty | None) -> bool:
    return isinstance(ty, (ListOf, DictOf)) or isinstance(ty, SetOf) and not ty.frozen or isinstance(ty, Record) and ty.mutable


def is_sequence(ty: Ty | None) -> bool:
    return isinstance(ty, (ListOf, TupleOf, SeqView))


def has_length(ty: Ty | None) -> bool:
    return is_sequence(ty) or ty == STR or isinstance(ty, (DictOf, SetOf))


def changed(stmts: Sequence[ast.AST], types: Mapping[str, Ty]) -> set[str]:
    """The variables that statements bind, and the objects that they can change."""
    found: set[str] = set()
    for node in (n for s in stmts for n in ast.walk(s)):
        if isinstance(node, (ast.Name, ast.Attribute, ast.Subscript)) and isinstance(node.ctx, ast.Store) and (name := root(node)):
            found.add(name)
        elif isinstance(node, ast.Call):
            used = [root(a) for a in node.args] + ([root(node.func)] if isinstance(node.func, ast.Attribute) else [])
            found |= {n for n in used if n is not None and is_mutable(types.get(n))}
    return found


@dataclass
class Effects:
    """What one round of a loop, or the body of a function, does. Every expression speaks about the state before it."""
    updates: dict[str, list[tuple[str, tuple[ast.expr, ...], tuple[ast.expr, ...]]]] = field(
        default_factory=dict[str, list[tuple[str, tuple[ast.expr, ...], tuple[ast.expr, ...]]]])    # target: kind, values, conditions
    leaves: list[list[ast.expr]] = field(default_factory=list[list[ast.expr]])                      # conditions of a way out

    def read(self, body: Sequence[ast.stmt], own: set[str], under: list[ast.expr], local: dict[str, ast.expr]) -> None:
        """`own`: the variables that are more than an abbreviation inside the body."""
        def meant(node: ast.expr) -> ast.expr:
            return replaced(node, local)

        def note(target: ast.expr, kind: str, *values: ast.expr) -> None:
            self.updates.setdefault(ast.unparse(target), []).append((kind, tuple(meant(v) for v in values), tuple(under)))

        under = [*under]
        for stmt in executable(body):
            match stmt:
                case ast.Assign([ast.Name(name)], value) if name not in own:
                    local[name] = meant(value)
                    if sum(1 for _ in ast.walk(local[name])) > LONG:
                        del local[name]
                case ast.Assign([ast.Subscript(target, key)], value):
                    note(target, "store", key, value)
                case ast.Assign([target], ast.BinOp(before, ast.Add() | ast.Sub() as op, value)) if ast.unparse(before) == ast.unparse(target):
                    note(target, "+" if isinstance(op, ast.Add) else "-", value)
                case ast.Assign([target], value) | ast.AnnAssign(target, _, ast.expr() as value):
                    note(target, "=", value)
                case ast.AugAssign(target, ast.Add(), value):
                    note(target, "+", value)
                case ast.AugAssign(target, ast.Sub(), value):
                    note(target, "-", value)
                case ast.Expr(ast.Call(ast.Attribute(target, "append" | "add" as method), [value])):
                    note(target, method, value)
                case ast.Expr(ast.Call(ast.Name("heappush" | "insort"), [target, _])):
                    note(ast.Call(ast.Name("len"), [target], []), "+", ast.Constant(1))
                case ast.Expr(ast.Call(ast.Attribute(target, "pop" | "popleft"))) | ast.Assign(_, ast.Call(ast.Attribute(target, "pop" | "popleft"))) \
                        | ast.Expr(ast.Call(ast.Name("heappop"), [target])) | ast.Assign(_, ast.Call(ast.Name("heappop"), [target])):
                    note(ast.Call(ast.Name("len"), [target], []), "-", ast.Constant(1))
                case ast.If(test, then, otherwise):
                    known = meant(test)
                    self.read(then, own, [*under, known], dict(local))
                    self.read(otherwise, own, [*under, negated(known)], dict(local))
                    if isinstance(then[-1], (ast.Return, ast.Raise, ast.Break)):
                        self.leaves.append([*under, known])
                    if isinstance(then[-1], ast.Continue):      # a round that is over took no other way out
                        under.append(negated(known))
                case _:
                    pass


@dataclass(frozen=True, slots=True)
class Facts:
    """What the guesses need to know about a function."""
    fn: FunctionNode
    types: Mapping[str, Ty]                     # of its variables
    fields: Mapping[str, Mapping[str, Ty]]      # of the records of the module

    @property
    def params(self) -> list[str]:
        a = self.fn.args
        return [p.arg for p in (*a.posonlyargs, *a.args, *a.kwonlyargs)]

    def sequences(self, among: Sequence[str]) -> list[str]:
        """The variables, and the fields of variables, that have elements at positions."""
        found = [(n, self.types[n]) for n in among]
        found += [(f"{n}.{f}", kind) for n, ty in found if isinstance(ty, Record) for f, kind in self.fields.get(ty.name, {}).items()]
        return [n for n, ty in found if is_sequence(ty) or ty == STR]


# --- loops --------------------------------------------------------------------------------------------------------------

def loops(fn: FunctionNode) -> list[Loop]:
    return [n for n in ast.walk(fn) if isinstance(n, (ast.For, ast.While))]


def _before(facts: Facts, loop: Loop) -> set[str]:
    """The variables that have a value when the loop starts."""
    inner = {id(n) for c in ast.walk(facts.fn) if isinstance(c, ast.comprehension) for n in ast.walk(c.target)}
    return {*facts.params, *(n.id for n in ast.walk(facts.fn) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
                             and n.lineno < loop.lineno and id(n) not in inner)}


def for_loop(facts: Facts, loop: Loop) -> Iterator[str]:
    """Guesses of invariants, the ones that say the most first."""
    fn, types = facts.fn, facts.types
    around = [n for n in loops(fn) if n is not loop and any(m is loop for m in ast.walk(n))]
    before = _before(facts, loop)
    moving = changed([loop], types) & before
    still = [n for n in types if n in before and n not in moving]
    first = _initial(fn, loop)
    effects = Effects()
    effects.read(loop.body, before, [], {})
    ways = _progress(loop, facts, [n for n in types if n in before], effects, first)

    for way in ways:
        yield from _repeated(way, effects, first, moving)
        yield from _collected(way, effects, first, moving)
        yield from _not_left(way, effects, moving)
    yield from _balanced(facts, effects, first, moving)
    ends = [r.value for r in ast.walk(fn) if isinstance(r, ast.Return) and r.value is not None and r.lineno > loop.lineno]
    if isinstance(loop, ast.While):             # what is compared by the test can be equal in the end
        sides = [(c.left, c.comparators[0]) for c in ast.walk(loop.test) if isinstance(c, ast.Compare)]
        ends += [other for a, b in sides for one, other in ((a, b), (b, a)) for end in ends if ast.unparse(end) == ast.unparse(one)]
    positions = [*dict.fromkeys(n for way in ways if way.target == "k" for n in way.inside if way.seen.endswith(f"{n})"))]
    for name, updates in effects.updates.items():               # the elements that no round has reached
        if any(kind == "store" for kind, _, _ in updates) and name in facts.params and is_sequence(types.get(name)):
            yield from (f"all({name}[k] == old({name})[k] for k in range({at}, len({name})))" for at in positions)
        for at in positions:                                    # and the ones that are filled in
            if len(updates) == 1 and updates[0][0] == "store" and not updates[0][2] and ast.unparse(updates[0][1][0]) == at:
                value = replaced(updates[0][1][1], {at: ast.Name("k")})
                if name not in names(value):
                    yield f"all({name}[k] == {ast.unparse(value)} for k in range({at}))"
    yield from _filled(first, moving)
    for name in [n for n in first if n in moving and names(first[n]) & moving]:
        yield f"{name} == {ast.unparse(first[name])}"
    for result, promise in promises(fn):
        for end in ends if result is not None else [None]:
            whole = promise if end is None or result is None else simplified(projected(replaced(promise, {result: end})))
            if isinstance(whole, ast.Constant):
                continue
            for way in ways:
                yield ast.unparse(replaced(whole, way.partly))
            for at in positions:
                yield from _up_to(at, whole)
            yield ast.unparse(whole)
    for outer in around:
        yield from map(ast.unparse, clauses(outer, "invariant"))
    for needed in (c for clause in clauses(fn, "requires") for c in conjuncts(clause)):
        if names(needed) & moving:
            yield ast.unparse(needed)
        copies: dict[str, ast.expr] = {ast.unparse(v): ast.Name(n) for n, v in first.items() if n in moving and isinstance(v, ast.Name)}
        if names(needed) & copies.keys():
            yield ast.unparse(replaced(needed, copies))
    yield from _frames(facts, [n for n in facts.params if n in moving])
    yield from _calls(facts, loop, ways)
    yield from bounds(facts, loop)

    counts = [*dict.fromkeys(way.count for way in ways)]
    for name in [n for n in types if n in moving and types[n] == INT][:SOME]:
        start = _start(name, first, moving)
        if name in effects.updates:
            yield from (f"{name} {op} {c} * ({way})" for way in counts for c in _constants(fn) for op in ("<=", ">="))
        for way in ways:
            if way.item is not None and way.item != name:
                yield from (f"all({name} >= {way.item} for {way.item} in {way.seen})", f"all({name} <= {way.item} for {way.item} in {way.seen})",
                            f"{name} in {way.seen}", *(f"{name} == {s} or {name} in {way.seen}" for s in start))
        yield from (f"{name} in {n}" for n in still if has_length(types[n]))
    for name in [n for n in types if n in moving and has_length(types[n])][:SOME]:
        yield from (f"all(e in {n} for e in {name})" for n in still if has_length(types[n]))
        for way in ways:
            if way.item is not None:
                yield from (f"all({way.item} in {name} for {way.item} in {way.seen})", f"all(e in {way.seen} for e in {name})")


def _up_to(position: str, claim: ast.expr) -> Iterator[str]:
    """`all(... for k in range(n))` for the numbers below a position. A variable with that name gets another one."""
    match claim:
        case ast.UnaryOp(ast.Not(), inner):
            yield from (f"not {part}" for part in _up_to(position, inner))
            return
        case ast.Call(ast.Name("all" | "any"), [ast.GeneratorExp(generators=[ast.comprehension(iter=ast.Call(ast.Name("range"), [*_, stop])), *_])]) \
                if ast.unparse(stop) != position:
            pass
        case _:
            return
    free = next(n for n in ("k", "m", "n", "p") if n not in names(claim))
    whole = replaced(claim, {position: ast.Name(free)}) if position in _bound(claim) else claim
    for every in (False, True):                                 # the first range, or all with the same end
        part = deepcopy(whole)
        for at, loop in enumerate(n for n in ast.walk(part) if isinstance(n, ast.comprehension)):
            match loop.iter:
                case ast.Call(ast.Name("range"), [*_, end]) as numbers if ast.unparse(end) == ast.unparse(stop) and (every or not at):
                    numbers.args[-1] = ast.Name(position)
                case _:
                    pass
        yield ast.unparse(part)


def _bound(node: ast.expr) -> set[str]:
    return {name for n in ast.walk(node) if isinstance(n, ast.comprehension) for name in names(n.target)}


def _start(name: str, first: Mapping[str, ast.expr], moving: set[str]) -> list[str]:
    """What a variable is before the loop, if that can still be said inside."""
    if name not in first or names(first[name]) & moving - _measured(first[name]):
        return []
    return [ast.unparse(first[name])]


def _filled(first: Mapping[str, ast.expr], moving: set[str]) -> Iterator[str]:
    """The lengths of the lists that start as `[x] * n`."""
    for name in sorted(moving & first.keys()):
        match first[name]:
            case ast.BinOp(ast.List([_]), ast.Mult(), size) if not names(size) & moving - _measured(size):
                yield f"len({name}) == {ast.unparse(size)}"
            case _:
                pass


def _measured(node: ast.expr) -> set[str]:
    """The names of which an expression uses only the length, which a loop seldom changes."""
    lengths = {id(part) for n in ast.walk(node) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "len"
               for arg in n.args for part in ast.walk(arg)}
    return names(node) - {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and id(n) not in lengths}


def bounds(facts: Facts, loop: Loop) -> Iterator[str]:
    """Comparisons of the numbers and lengths that a loop changes with what is around them."""
    fn, types = facts.fn, facts.types
    before = _before(facts, loop)
    moving = changed([loop], types) & before
    first = _initial(fn, loop)
    effects = Effects()
    effects.read(loop.body, before, [], {})
    ints = [n for n in types if n in before and types[n] == INT]
    lengths = [f"len({n})" for n in types if n in before and has_length(types[n])]
    counts = [*dict.fromkeys(way.count for way in _progress(loop, facts, [n for n in types if n in before], effects, first))]
    limits = [ast.unparse(e) for c in ast.walk(loop.test) if isinstance(c, ast.Compare) for e in (c.left, *c.comparators)] \
        if isinstance(loop, ast.While) else []
    for c in ast.walk(loop.test) if isinstance(loop, ast.While) else ():        # the last round goes one further
        if isinstance(c, ast.Compare) and isinstance(c.ops[0], (ast.GtE, ast.LtE)) and not isinstance(c.left, ast.Constant):
            limit = ast.unparse(c.comparators[0])
            past = ("-1" if limit == "0" else f"{limit} - 1") if isinstance(c.ops[0], ast.GtE) else f"{limit} + 1"
            yield f"{ast.unparse(c.left)} {'>=' if isinstance(c.ops[0], ast.GtE) else '<='} {past}"
    for name in [n for n in ints if n in moving][:SOME]:
        start = _start(name, first, moving)
        ends_at = [f"{s} + {c}" for s in start if s != "0" for c in counts]
        for term in dict.fromkeys([*ends_at, *start, "0", *counts, *limits, *lengths[:SOME], *[n for n in ints if n != name][:SOME]]):
            if name not in names(parsed(term)):
                yield from (f"{name} == {term}", f"{name} <= {term}", f"{name} >= {term}")
    for name in [n for n in types if n in moving and has_length(types[n])][:SOME]:
        yield from (f"len({name}) {op} {term}" for term in dict.fromkeys([*counts, *lengths[:SOME]]) if term != f"len({name})" for op in ("==", "<="))


def measure(loop: Loop) -> str | None:
    """What gets smaller in every round of a `while` loop, by its test or by the first way out."""
    if not isinstance(loop, ast.While):
        return None
    found = [(d, test) for test in conjuncts(loop.test) if (d := _distance(test, loop, True)) is not None]
    always = changed([s for s in executable(loop.body) if not isinstance(s, ast.If)], {})
    for distance, test in found:
        if names(test) & always:
            return distance
    if len(found) > 1 and all(" - " in d for d, _ in found):    # each round changes one of them
        return " + ".join(d for d, _ in found)
    if found:
        return found[0][0]
    for stmt in executable(loop.body):
        if isinstance(stmt, ast.If) and isinstance(stmt.body[-1], (ast.Break, ast.Return)) and (last := _distance(stmt.test, loop, False)) is not None:
            return last
    return None


def _distance(test: ast.expr, loop: Loop, holds: bool) -> str | None:
    """How far a comparison is from ending a loop. `holds`: the loop goes on while it holds, and not until it does."""
    match test:
        case ast.Name() | ast.Attribute(ast.Name()):
            return f"len({ast.unparse(test)})" if holds else None
        case ast.Compare(ast.Call(ast.Name("len"), [ast.Name(name)]), [ast.Gt()], [ast.Constant(0)]) if holds and any(
                isinstance(n, ast.Attribute) and n.attr in ("append", "extend") and root(n) == name for n in ast.walk(loop)):
            return name                         # a worklist: its elements have parts
        case ast.Compare(ast.Name(one), [ast.NotEq()], [right]) if holds and one in (smaller := _lowered(loop)):
            if isinstance(right, ast.Name) and right.id in smaller:
                return f"{one} + {right.id}"
            return one if ast.unparse(right) == "0" else f"{one} - {_operand(right)}"
        case ast.Compare(left, [op], [right]):
            down = isinstance(op, (ast.Gt, ast.GtE) if holds else (ast.Lt, ast.LtE)) or not holds and isinstance(op, ast.Eq)
            up = isinstance(op, (ast.Lt, ast.LtE, ast.NotEq) if holds else (ast.Gt, ast.GtE))
            if not (down or up):
                return None
            more, less = (left, right) if down else (right, left)
            one = " + 1" if isinstance(op, (ast.LtE, ast.GtE) if holds else (ast.Lt, ast.Gt)) else ""
            return ast.unparse(more) + ("" if ast.unparse(less) == "0" else f" - {_operand(less)}") + one
        case _:
            return None


def _lowered(loop: Loop) -> set[str]:
    """The variables from which a loop takes something away."""
    found: set[str] = set()
    for node in ast.walk(loop):
        match node:
            case ast.AugAssign(ast.Name(name), ast.Sub()):
                found.add(name)
            case ast.Assign([ast.Name(name)], ast.BinOp(ast.Name(before), ast.Sub())) if name == before:
                found.add(name)
            case _:
                pass
    return found


def _operand(node: ast.expr) -> str:
    return f"({ast.unparse(node)})" if isinstance(node, (ast.BinOp, ast.IfExp, ast.BoolOp, ast.Compare)) else ast.unparse(node)


def _constants(fn: FunctionNode) -> list[str]:
    """The numbers in the contract of a function."""
    found = {n.value for _, promise in promises(fn) for n in ast.walk(promise) if isinstance(n, ast.Constant) and type(n.value) is int}
    return [str(n) for n in sorted(found - {0, 1})][:SOME]


@dataclass(frozen=True, slots=True)
class _Way:
    """How to speak about the rounds that are over."""
    target: str                                 # of a comprehension over them
    seen: str                                   # what it goes over
    count: str                                  # how many there are
    item: str | None                            # the target, if it is one element of a collection
    inside: Mapping[str, ast.expr]              # what an expression of the body becomes in the comprehension
    partly: Mapping[str, ast.expr]              # what an expression about everything becomes


def _progress(loop: Loop, facts: Facts, before: Sequence[str], effects: Effects, first: Mapping[str, ast.expr]) -> list[_Way]:
    sequences = facts.sequences(before)
    if isinstance(loop, ast.While):
        found: list[_Way] = []
        for index, updates in effects.updates.items():
            steps = {(kind, ast.unparse(values[-1])) for kind, values, _ in updates if isinstance(values[-1], ast.Constant)}
            if len(steps) != 1 or len(updates) != 1 or facts.types.get(index) != INT:
                continue
            (kind, amount), = steps
            tests = [c for c in ast.walk(loop.test) if isinstance(c, ast.Compare) and ast.unparse(c.left) == index]
            begin = ast.unparse(first[index]) if index in first else "0"
            if kind == "+":
                limits = {k: v for c in tests for k, v in _limits(index, c.comparators[0], first, isinstance(c.ops[0], ast.LtE)).items()}
                found += _by_position(index, "", limits, sequences)
                if not begin.isdigit():
                    found += _by_position(index, begin, limits, sequences)
            elif kind == "-" and amount == "1":
                ends = {f"{type(c.ops[0]).__name__} {ast.unparse(c.comparators[0])}" for c in tests}
                found += _downwards(index, begin, bool(ends & {"GtE 0", "Gt -1", "NotEq -1"}), sequences)
        return found
    match loop.target, loop.iter:
        case ast.Name(index), ast.Call(ast.Name("range"), [stop]) if index != "_":
            return _by_position(index, "", _limits(index, stop, first), sequences)
        case ast.Name(index), ast.Call(ast.Name("range"), [start, stop]):
            return _by_position(index, ast.unparse(start), _limits(index, stop, first), sequences)
        case ast.Name(index), ast.Call(ast.Name("range"), [start, stop, step]) if ast.unparse(step) == "-1" and ast.unparse(stop) == "-1":
            return _downwards(index, ast.unparse(start), True, sequences)
        case ast.Tuple([ast.Name(index), ast.Name(item)]), ast.Call(ast.Name("enumerate"), [collection]) if "_" not in (index, item):
            name = ast.unparse(collection)
            part = parsed(f"{name}[:{index}]")
            whole = {name: part, f"len({name})": parsed(index)}
            return [_Way(item, f"{name}[:{index}]", index, item, {}, whole), _Way(f"{index}, {item}", f"done({ast.unparse(loop.iter)})", index, None, {}, whole)]
        case _:
            target, source = ast.unparse(loop.target), ast.unparse(loop.iter)
            seen = f"done({source})"
            whole = {source: parsed(seen)}
            if isinstance(loop.iter, ast.Call) and len(loop.iter.args) == 1 and target == "_":
                whole[ast.unparse(loop.iter.args[0])] = parsed(f"len({seen})")
            return [_Way(target, seen, f"len({seen})", target if isinstance(loop.target, ast.Name) and target != "_" else None, {}, whole)]


def _limits(index: str, stop: ast.expr, first: Mapping[str, ast.expr], included: bool = False) -> dict[str, ast.expr]:
    """What the end of a loop is, in terms of the counter, which reaches `stop`. `included`: it goes one further."""
    def back(n: int) -> ast.expr:
        return parsed(index if n == 0 else f"{index} - {n}" if n > 0 else f"{index} + {-n}")

    match stop:
        case ast.Constant():
            return {}
        case ast.BinOp(whole, ast.Add() | ast.Sub() as op, ast.Constant(int() as n)):
            return {ast.unparse(stop): back(included), ast.unparse(whole): back(included + (n if isinstance(op, ast.Add) else -n))}
        case _:
            known = first.get(ast.unparse(stop))                # `n = len(xs)`
            return {ast.unparse(s): back(included) for s in (stop, known) if s is not None and not isinstance(s, ast.Constant)}


def _by_position(index: str, start: str, limits: Mapping[str, ast.expr], sequences: Sequence[str]) -> list[_Way]:
    """The rounds of a loop that counts a position up from `start`."""
    cut = {n: parsed(f"{n}[{start}:{index}]") for n in sequences}
    whole = {**limits, **{f"len({n})": parsed(index) for n in sequences}, **cut}
    rounds = f"range({start}, {index})" if start else f"range({index})"
    count = f"{index} - {start}" if start else index
    return [_Way("k", rounds, count, None, {index: parsed("k")}, limits),
            *(_Way("e", f"{n}[{start}:{index}]", count, "e", {f"{n}[{index}]": parsed("e")}, whole) for n in sequences)]


def _downwards(index: str, start: str, to_zero: bool, sequences: Sequence[str]) -> list[_Way]:
    """The rounds of a loop that counts a position down from `start`. `to_zero`: the last round is the one with 0, and not with 1."""
    done = f"{index} + 1" if to_zero else index
    here = index if to_zero else f"{index} - 1"
    first = start if not to_zero else start.removesuffix(" - 1") if start.endswith(" - 1") else f"{start} + 1"
    return [_Way("k", f"range({done}, {first})", f"{first} - {done}" if done == index else f"{first} - {index} - 1", None, {here: parsed("k")}, {}),
            *(_Way("e", f"{n}[{done}:]", f"len({n}) - {index}" + " - 1" * to_zero, "e", {f"{n}[{here}]": parsed("e")}, {n: parsed(f"{n}[{done}:]")})
              for n in sequences)]


def _initial(fn: FunctionNode, loop: Loop) -> dict[str, ast.expr]:
    """The last values that the variables got before a loop."""
    found: dict[str, ast.expr] = {}
    for node in sorted((n for n in ast.walk(fn) if isinstance(n, (ast.Assign, ast.AnnAssign)) and n.lineno < loop.lineno), key=lambda n: n.lineno):
        match node:
            case ast.Assign([ast.Name(name)], value) | ast.AnnAssign(ast.Name(name), _, ast.expr() as value):
                found[name] = value
            case ast.Assign([ast.Tuple(targets)], ast.Tuple(values)) if len(targets) == len(values):
                found |= {t.id: v for t, v in zip(targets, values, strict=True) if isinstance(t, ast.Name)}
            case _:
                pass
    return found


def _repeated(way: _Way, effects: Effects, first: Mapping[str, ast.expr], moving: set[str]) -> Iterator[str]:
    """What a variable is after some rounds, if every round adds one thing to it."""
    for name, updates in effects.updates.items():
        if len(updates) != 1 or name not in first or name in names(parsed(way.count)):
            continue
        kind, values, tests = updates[0]
        start = ast.unparse(first[name])
        values, tests = tuple(replaced(v, way.inside) for v in values), tuple(replaced(t, way.inside) for t in tests)
        if any(names(e) & moving for e in (*values, *tests)):
            continue
        each = f"for {way.target} in {way.seen}{both(tests)}"
        value = ast.unparse(values[-1])
        plain = value == way.target and not tests
        match kind:
            case "+" if start == "''":
                if plain:
                    yield f"{name} == {way.seen}"
            case "+" | "-":
                total = f"sum({way.seen})" if plain else f"sum({value} {each})"
                yield f"{name} == {total}" if start == "0" and kind == "+" else f"{name} == {start} {kind} {total}"
            case "append" if start == "[]":
                yield f"{name} == {way.seen}" if plain else f"{name} == [{value} {each}]"
            case "add" if start == "set()":
                yield f"{name} == {{{value} {each}}}"
            case "store" if start == "{}":
                yield f"{name} == {{{ast.unparse(values[0])}: {value} {each}}}"
            case "=" if start in ("True", "False") and value in ("True", "False") and start != value and tests:
                test = " and ".join(f"({ast.unparse(t)})" for t in tests)
                some = f"any({test} for {way.target} in {way.seen})"
                yield f"{name} == {some}" if value == "True" else f"{name} == (not {some})"
            case _:
                pass


def _collected(way: _Way, effects: Effects, first: Mapping[str, ast.expr], moving: set[str]) -> Iterator[str]:
    """The keys that a dictionary or a set has after some rounds, if every round adds one unless it is there."""
    for name, updates in effects.updates.items():
        start = ast.unparse(first[name]) if name in first else ""
        if start not in ("{}", "set()") or any(kind not in ("store", "add") for kind, _, _ in updates):
            continue
        keys = {ast.unparse(replaced(values[0], way.inside)) for _, values, _ in updates}
        tests = {ast.unparse(t) for _, values, tests in updates for t in tests if ast.unparse(t) not in _absent(ast.unparse(values[0]), name)}
        if len(keys) == 1 and not tests and not names(parsed(key := keys.pop())) & moving:
            yield f"{name if start == 'set()' else f'set({name})'} == {{{key} for {way.target} in {way.seen}}}"


def _absent(key: str, name: str) -> tuple[str, ...]:
    return f"{key} not in {name}", f"not {key} in {name}", f"not ({key} in {name})"


def _balanced(facts: Facts, effects: Effects, first: Mapping[str, ast.expr], moving: set[str]) -> Iterator[str]:
    """Two numbers that change by the same amount in every round."""
    steps: list[tuple[str, str, str, str]] = []                 # target, kind, amount, value before the loop
    for target, updates in effects.updates.items():
        node = parsed(target)
        inner = node.args[0] if isinstance(node, ast.Call) else node
        if len(updates) == 1 and updates[0][0] in ("+", "-", "append") and not updates[0][2]:
            kind, values, _ = updates[0]
            name = f"len({target})" if kind == "append" else target
            start = ast.unparse(first[target]) if target in first and not names(first[target]) & moving else \
                f"old({name})" if root(inner) in facts.params else None
            if start is not None:
                steps.append((name, "+" if kind == "append" else kind, "1" if kind == "append" else ast.unparse(values[-1]), "0" if start == "[]" else start))
    for at, (one, up, amount, start) in enumerate(steps):
        for other, way, same, begin in steps[at + 1:]:
            if amount == same:
                sign = "-" if up == way else "+"
                yield f"{one} {sign} {other} == {start}" + ("" if begin == "0" else f" {sign} {begin}")


def _not_left(way: _Way, effects: Effects, moving: set[str]) -> Iterator[str]:
    """No earlier round took a way out of the loop."""
    for tests in effects.leaves:
        inside = [replaced(t, way.inside) for t in tests]
        if not any(names(t) & moving for t in inside):
            test = inside[0] if len(inside) == 1 else ast.BoolOp(ast.And(), inside)
            yield f"all({ast.unparse(negated(test))} for {way.target} in {way.seen})"


def _frames(facts: Facts, params: Sequence[str]) -> Iterator[str]:
    """What stays the same in an object that a function can change."""
    for name in params:
        ty = facts.types.get(name)
        if isinstance(ty, Record) and ty.mutable:
            for part, kind in facts.fields.get(ty.name, {}).items():
                yield f"{name}.{part} == old({name}.{part})"
                if has_length(kind):
                    yield f"len({name}.{part}) == len(old({name}.{part}))"
                if isinstance(kind, (DictOf, SetOf)):
                    yield f"all(k in {name}.{part} for k in old({name}.{part}))"
                    yield f"all(k in old({name}.{part}) for k in {name}.{part})"
        elif is_mutable(ty):
            yield f"len({name}) == len(old({name}))"
            if isinstance(ty, (DictOf, SetOf)):
                yield f"all(k in {name} for k in old({name}))"
                yield f"all(k in old({name}) for k in {name})"


def _calls(facts: Facts, loop: Loop, ways: Sequence[_Way]) -> Iterator[str]:
    """How often a loop has called the methods of a capability, and that it goes on only after a failure."""
    used = {ast.unparse(n.func): None for n in ast.walk(loop) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
            and isinstance(n.func.value, ast.Name) and isinstance(facts.types.get(n.func.value.id), Cap)}
    for method in used:
        yield f"all(not c.ok for c in calls({method}))"
        yield f"all(c.ok for c in calls({method}))"
        for way in ways:
            yield f"len(calls({method})) == {way.count}"
            yield f"len(calls({method})) <= {way.count}"


# --- functions that are called --------------------------------------------------------------------------------------------

def result_of(body: Sequence[ast.stmt], local: dict[str, ast.expr]) -> ast.expr | None:
    """The result as an expression, if there are only definitions and decisions in front of it."""
    for at, stmt in enumerate(executable(body)):
        match stmt:
            case ast.Assign([ast.Name(name)], value):
                local[name] = replaced(value, local)
            case ast.Return(ast.expr() as value):
                return replaced(value, local)
            case ast.If(test, then, otherwise):
                rest = executable(body)[at + 1:]
                yes, no = result_of([*then, *rest], dict(local)), result_of([*otherwise, *rest], dict(local))
                return ast.IfExp(replaced(test, local), yes, no) if yes is not None and no is not None else None
            case _:
                return None
    return None


def for_function(facts: Facts, wanted: Sequence[tuple[ast.expr, Mapping[str, ast.expr]]]) -> Iterator[str]:
    """Guesses of postconditions. `wanted`: open goals of callers, with the parameters in the place of their arguments."""
    fn, types = facts.fn, facts.types
    returns = fn.returns is not None and not (isinstance(fn.returns, ast.Constant) and fn.returns.value is None)
    whole = result_of(fn.body, {}) if returns else None
    if whole is not None:
        yield f"lambda r: r == {ast.unparse(whole)}" if isinstance(whole, (ast.Name, ast.Constant)) else f"lambda r: r == ({ast.unparse(whole)})"
    for goal, given in wanted:
        yield f"lambda r: {ast.unparse(replaced(goal, given))}" if returns else ast.unparse(replaced(goal, given))
    effects = Effects()
    effects.read(fn.body, set(facts.params), [], {})
    moving = changed(executable(fn.body), types)
    before = {n: parsed(f"old({n})") for n in facts.params if n in moving and is_mutable(types.get(n))}
    for target, updates in effects.updates.items():
        if len(updates) == 1 and target.split(".")[0] in before and not effects.leaves:
            kind, values, tests = updates[0]
            new = [ast.unparse(replaced(v, before)) for v in values]
            text = {"=": new[-1], "+": f"old({target}) + {new[-1]}", "-": f"old({target}) - {new[-1]}", "append": f"old({target}) + [{new[-1]}]",
                    "add": f"old({target}) | {{{new[-1]}}}", "store": f"old({target}) | {{{new[0]}: {new[-1]}}}"}[kind]
            test = " and ".join(f"({ast.unparse(replaced(t, before))})" for t in tests)
            yield f"{target} == ({text} if {test} else old({target}))" if tests else f"{target} == {text}"
    yield from _frames(facts, [n for n in facts.params if n in moving])
    if not returns:
        return
    yield from ("lambda r: r >= 0", "lambda r: r > 0")
    for name in facts.params:
        ty = types.get(name)
        if ty == INT:
            yield from (f"lambda r: r {op} {name}" for op in ("==", "<=", ">="))
        elif has_length(ty) and not isinstance(ty, TupleFix):
            yield from (f"lambda r: len(r) == len({name})", f"lambda r: len(r) <= len({name})", f"lambda r: r <= len({name})",
                        f"lambda r: r in {name}", f"lambda r: all(x in {name} for x in r)", f"lambda r: all(x in r for x in {name})")
        elif ty == BOOL:
            yield from (f"lambda r: r == {name}", f"lambda r: r == (not {name})")
