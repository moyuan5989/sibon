"""What a loop computes, as functions of the sequence and of the variables before the first round.

A loop that adds something to a number, a list or a dictionary in some rounds computes the sum of a comprehension, or a comprehension. Of any
other `total`, `for x in xs: total = step(total, x, k)` makes `fold(xs, k, total)`. A definition can contain it, and two loops that do the same
have the same function, whatever their variables are called. So they are known to agree without an invariant.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING

from sibon.tool.bir import ir
from sibon.tool.types.ty import INT as INTEGER
from sibon.tool.types.ty import ListOf, Record, Ty
from sibon.tool.vc.state import Exit, State, assigned, path_condition, writes
from sibon.tool.vc.terms import FALSE, INT, TRUE, Term, Unsupported, and_, captures, eq, implies, ite, not_, num, number_of, offset, or_, rewrite, settled, substitute, subterms, var, variables
from sibon.tool.vc.theory import Theory, fits
from sibon.tool.vc.values import Binding, Val, Values, View

if TYPE_CHECKING:
    from sibon.tool.vc.execute import Executor

BREAK, RETURN = num(1), num(2)


@dataclass(frozen=True, slots=True)
class Fold:
    """The value of the first variable of `state` after the rounds over a sequence. `after`: what the round for `x` makes of each variable."""
    x: Term
    captured: tuple[Term, ...]
    state: tuple[Term, ...]
    after: tuple[Term, ...]


@dataclass(frozen=True, slots=True)
class Local:
    """A variable that lives longer than a round. An object has a part for each field."""
    ty: Ty
    parts: Sequence[Val]


@dataclass(frozen=True, slots=True)
class Summary:
    """One loop of a function.

    `stop`: 0 as long as the loop goes on, and BREAK or RETURN when a round has left it. Then no other one changes anything.
    """
    source: Term
    x: Term
    variables: Mapping[str, Local]
    after: Mapping[Term, Term]
    before: Mapping[Term, Term]
    stop: Term | None
    returned: Val | None


@dataclass(frozen=True, slots=True)
class End:
    """What is known when a loop is over, or after some rounds."""
    variables: Mapping[str, Local]
    stop: Term
    returned: Val | None


class Folds:
    def __init__(self, theory: Theory, image: Callable[[Term, Term, Term, Sequence[Term], str], Term]) -> None:
        self.theory = theory
        self._image = image
        self.made: dict[str, Fold] = {}
        self._names: dict[tuple[str, tuple[Term, ...]], str] = {}

    def rounds(self, source: Term, x: Term, after: Mapping[Term, Term], before: Mapping[Term, Term], count: Term | None = None) -> dict[Term, Term]:
        """The values of variables after a loop over `source`, or after `count` rounds. `after`: what one round for the element `x` makes of them."""
        return {v: self._value(source, x, after, before, count, v) for v in after}

    def _value(self, source: Term, x: Term, after: Mapping[Term, Term], before: Mapping[Term, Term], count: Term | None, first: Term) -> Term:
        if after[first] == first:
            return before[first]
        state = _needed(first, after)
        source, x, rounds = self.theory.by_columns(source, x, tuple(after[v] for v in state))
        if count is not None:
            source = self.theory.take(source, count)
        if len(state) == 1 and (added := self._added(first, rounds[0])) is not None and not {first} & {v for t in added for v in variables(t)}:
            return self._collected(source, x, before[first], *added)
        captured = captures(rounds, (x, *state))
        new = {x: var("x", x.sort)} | {t: var(f"{kind}.{i}", t.sort) for kind, terms in (("c", captured), ("v", state)) for i, t in enumerate(terms)}
        fold = Fold(new[x], tuple(new[t] for t in captured), tuple(new[t] for t in state), tuple(substitute(t, new) for t in rounds))
        return self.theory.call(self._name(source.sort, fold), source, *captured, *(before[v] for v in state))

    def _added(self, v: Term, new: Term) -> tuple[Term, ...] | None:
        """When a round adds something to `v`, and what: a number, an element, or a key and a value."""
        if new == v:
            return (FALSE,)
        if new.op == "ite":
            test, *branches = new.args
            one, other = (self._added(v, b) for b in branches)
            if one is None or other is None:
                return None
            condition = or_((and_((test, one[0])), and_((not_(test), other[0]))))
            return condition, *(ite(test, a, b) for a, b in zip(one[1:] or other[1:], other[1:] or one[1:], strict=True))
        if v.sort == INT:
            found = offset(new, v)
            return None if found is None or found[0] != 1 else (TRUE, found[1])
        return (TRUE, *new.args[1:]) if new.args[:1] == (v,) and new.op in (f"append.{v.sort}", f"set.{v.sort}") else None

    def _collected(self, source: Term, x: Term, start: Term, condition: Term, *parts: Term) -> Term:
        theory = self.theory
        if start.sort == INT:
            return start + theory.on("sum", self._image(source, x, condition, parts, theory.sort(ListOf(INTEGER))))
        made = self._image(source, x, condition, parts, start.sort)
        if len(parts) == 2:
            return made if start.op == f"empty.{start.sort}" else theory.on("merged", start, made)
        if condition == TRUE and parts[0] == x and source.sort == start.sort:
            made = source
        return made if start == theory.nil(start.sort) else theory.concat(start, made)

    def end(self, loop: Summary, count: Term | None = None) -> End:
        found = self.rounds(loop.source, loop.x, loop.after, loop.before, count)
        returned = None if loop.returned is None else Val(found.get(loop.returned.term, loop.returned.term), loop.returned.ty)
        variables = {n: replace(v, parts=[Val(found[p.term], p.ty) for p in v.parts]) for n, v in loop.variables.items()}
        return End(variables, num(0) if loop.stop is None else found[loop.stop], returned)

    def _name(self, source: str, fold: Fold) -> str:
        name = self._names.get((source, fold.after))
        if name is None:
            name = self._names[source, fold.after] = f"fold.{len(self._names)}"
            self.made[name] = fold
            self.theory.declare(name, (source, *(t.sort for t in (*fold.captured, *fold.state))), fold.state[0].sort)
            self._axioms(name, source, fold)
        return name

    def _axioms(self, name: str, source: str, fold: Fold) -> None:
        theory, s, t = self.theory, var("s", source), var("t", source)
        after, before = dict(zip(fold.state, fold.after, strict=True)), {v: v for v in fold.state}
        others = [*fold.captured, *fold.state]

        def whole(sequence: Term, start: Sequence[Term] = fold.state) -> Term:
            return theory.call(name, sequence, *fold.captured, *start)

        none, longer, both = theory.nil(source), theory.append(s, fold.x), theory.concat(s, t)
        theory.axiom(f"nil {name}", others, eq(whole(none), fold.state[0]), whole(none))
        so_far = self.rounds(s, fold.x, after, before)
        theory.axiom(f"append {name}", [s, fold.x, *others], implies(fits(source, fold.x), eq(whole(longer), substitute(fold.after[0], so_far))), whole(longer))
        theory.axiom(f"concat {name}", [s, t, *others], eq(whole(both), whole(t, [so_far[v] for v in fold.state])), whole(both))


def _needed(first: Term, after: Mapping[Term, Term]) -> list[Term]:
    """The variables that the value of `first` depends on, in the order of their first use."""
    found = [first]
    for v in found:
        found += [u for u in variables(after[v]) if u in after and u not in found]
    return found


# --- the loops of a program -------------------------------------------------------------------------------------------

def _types(values: Values, ty: Ty) -> list[Ty]:
    """The types of the parts of a variable."""
    info = values.theory.module.records[ty.name] if isinstance(ty, Record) and ty.mutable else None
    return [ty] if info is None or info.abstract or not info.fields else [f.ty for f in info.fields]


def in_parts(values: Values, ty: Ty, value: Binding | None) -> list[Val]:
    if not isinstance(value, Val):
        raise Unsupported("a comprehension that lives longer than a round, in a definition")
    value = values.coerce(value, ty)
    return [value] if _types(values, ty) == [ty] or not isinstance(ty, Record) else \
        [values.field(value, f.name) for f in values.theory.module.records[ty.name].fields]


def whole(values: Values, local: Local) -> Val:
    sort = values.theory.sort(local.ty)
    return local.parts[0] if _types(values, local.ty) == [local.ty] else Val(values.theory.new(sort, [p.term for p in local.parts]), local.ty)


def summary(executor: Executor, loop: ir.For, view: View) -> Summary:
    """What a loop makes of the variables that it changes, as functions of their values in the state of the executor."""
    context, values, theory = executor.context, executor.values, executor.theory
    fn = context.functions.get(executor.function)
    if loop.element is not None or fn is None:
        raise Unsupported("a loop that changes its elements, in a definition")
    source, before, known = view.whole(), executor.now.env, context.counter
    declared, target = context.local_types(fn.name), assigned((replace(loop, body=()),))
    executor.depth += 1
    mark = f"@{executor.scope}{executor.depth}"
    x = var(f"x{mark}", theory.elements[source.sort])
    found: dict[str, Local] = {}
    for name in dict.fromkeys(w.name for w in writes(loop.body) if w.name in before and w.name not in target):
        ty = declared.get(name) or executor.root(name).ty
        found[name] = Local(ty, [Val(var(f"{name}{i}{mark}", theory.sort(part)), part) for i, part in enumerate(_types(values, ty))])
    with executor.aside(State({**before, **{n: whole(values, v) for n, v in found.items()}}), pure=True), executor.sink() as exits:
        for again in loop.views:
            executor.state = executor.now.bind(again.name, executor.load(again.place))
        executor.bind_target(loop.target, view.wrap(x))
        executor.block(loop.body)
        if executor.state is not None:
            exits.append(Exit("continue", executor.state))
    executor.depth -= 1

    ends = [(path_condition(e.state), e) for e in exits if e.kind != "raise"]
    after: dict[Term, Term] = {}
    start: dict[Term, Term] = {}
    for name, local in found.items():
        ended = [(test, local.parts if e.kind == "return" else in_parts(values, local.ty, e.state.env.get(name))) for test, e in ends]    # nobody reads it
        for i, (v, first) in enumerate(zip(local.parts, in_parts(values, local.ty, before[name]), strict=True)):
            after[v.term] = values.choose([(test, parts[i]) for test, parts in ended], v.ty).term if ended else v.term
            start[v.term] = first.term
    stop = returned = None
    if any(e.kind in ("break", "return") for _, e in ends):
        stop = var(f"%stop{mark}", INT)
        goes_on = eq(stop, num(0))
        after = {v: ite(goes_on, new, v) for v, new in after.items()}
        how = [(test, Val({"break": BREAK, "return": RETURN}.get(e.kind, num(0)), INTEGER)) for test, e in ends]
        after[stop], start[stop] = ite(goes_on, values.choose(how, INTEGER).term, stop), num(0)
        given = [(test, values.coerce(e.value or values.constant(None), fn.result)) for test, e in ends if e.kind == "return"]
        if len({v.term for _, v in given}) == 1 and not {x, *after} & {*variables(given[0][1].term)}:
            returned = given[0][1]
        elif given:
            returned = Val(var(f"%returned{mark}", theory.sort(fn.result)), fn.result)
            value = values.choose([*given, (TRUE, returned)], fn.result).term
            after[returned.term], start[returned.term] = ite(goes_on, value, returned.term), theory.unset(returned.term.sort)
    if any((number_of(t) or 0) > known for t in subterms(after.values())):
        raise Unsupported("a value that is not a function of the variables, in a definition")
    return Summary(source, x, found, {v: settled(_read(theory, t)) for v, t in after.items()}, start, stop, returned)


def _read(theory: Theory, term: Term) -> Term:
    """With the field of each object that a condition chooses in the place of the field of the chosen one. So the fields stay independent."""
    fields = {field: (cases[0].name, n) for cases in theory.datatypes.values() if len(cases) == 1 for n, (field, _) in enumerate(cases[0].fields)}

    def of(whole: Term, constructor: str, n: int) -> Term | None:
        if whole.op == constructor:
            return whole.args[n]
        if whole.op != "ite":
            return None
        one, other = (of(w, constructor, n) for w in whole.args[1:])
        return None if one is None or other is None else ite(whole.args[0], one, other)

    return rewrite(term, lambda t: of(t.args[0], *fields[t.op]) if t.op in fields else None)
