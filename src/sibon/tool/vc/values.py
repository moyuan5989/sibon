"""Typed values of symbolic execution, and the conversions between the representations of types."""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

from sibon.tool.bir import ir
from sibon.tool.types.symbols import Module
from sibon.tool.types.ty import (
    BOOL, INT, NEVER, NONE, STR, Choice, DictOf, Exc, ListOf, MapView, Member, Never, Record, SeqView, SetOf, TupleFix, TupleOf, Ty, Union, Unknown,
    element, is_subtype, members, runtime_class, show, union,
)
from sibon.tool.vc.terms import TRUE, Term, Unsupported, and_, app, compare, eq, ite, not_, num, or_, truth
from sibon.tool.vc.theory import TEXT, Theory


@dataclass(frozen=True, slots=True)
class Val:
    term: Term
    ty: Ty


@dataclass(frozen=True, slots=True)
class Lazy:
    """A comprehension that its consumer turns into a quantifier or a sequence."""
    comprehension: ir.Comprehension
    env: Mapping[str, Val | Lazy]


type Binding = Val | Lazy


@dataclass(frozen=True, slots=True)
class View:
    """An iterator: `item(i)` for `0 <= i < count`. `whole()` is the sequence of raw elements; `wrap` gives their value."""
    count: Term
    item: Callable[[Term], Val]
    whole: Callable[[], Term]
    wrap: Callable[[Term], Val]


def is_sequence(ty: Ty) -> bool:
    return isinstance(ty, (ListOf, TupleOf, SeqView))


def is_mapping(ty: Ty) -> bool:
    return isinstance(ty, (DictOf, MapView))


def holds_mapping(ty: Ty, module: Module, seen: tuple[str, ...] = ()) -> bool:
    """Whether there is a dictionary inside."""
    match ty:
        case Record(name, True) if name not in seen:
            return any(holds_mapping(f.ty, module, (*seen, name)) for f in module.records[name].fields)
        case DictOf() | MapView():
            return True
        case TupleFix(parts) | Union(parts):
            return any(holds_mapping(t, module, seen) for t in parts)
        case ListOf(elem) | TupleOf(elem) | SeqView(elem):
            return holds_mapping(elem, module, seen)
        case _:
            return False


def joined(a: Ty, b: Ty) -> Ty:
    """The type of a value that comes from one of two places."""
    if is_subtype(a, b):
        return b
    if is_subtype(b, a):
        return a
    parts = list(members(a))
    for part in members(b):
        same = next((i for i, p in enumerate(parts) if runtime_class(p) == runtime_class(part)), None)
        if same is None:
            parts.append(part)
        elif is_subtype(parts[same], part):
            parts[same] = part
        elif not is_subtype(part, parts[same]):
            raise Unsupported(f"a value that is `{show(parts[same])}` or `{show(part)}`")
    return union(parts)


class Values:
    """Conversions and operations that need the theory but no state."""

    def __init__(self, theory: Theory) -> None:
        self.theory = theory

    # --- conversions --------------------------------------------------------------------------------------

    def coerce(self, value: Val, want: Ty) -> Val:
        """The same Python value in the representation of `want`. A union is projected to a member it is known to be."""
        got = value.ty
        if got == want or isinstance(want, Unknown):
            return value
        if isinstance(got, Union):
            if isinstance(want, Union) and self.theory.sort(got) == self.theory.sort(want):
                return Val(value.term, want)
            wanted = {runtime_class(m) for m in members(want)}
            cases = [(test, self.coerce(part, want)) for test, part in self.cases(value) if runtime_class(part.ty) in wanted]
            return self.choose(cases, want)
        if isinstance(want, Union):
            member = next((m for m in want.members if runtime_class(m) == runtime_class(got)), None)
            if member is None:
                raise Unsupported(f"`{show(got)}` as `{show(want)}`")
            inner = self.coerce(value, member)
            return Val(self.theory.inject(self.theory.sort(want), runtime_class(member), inner.term), want)
        if isinstance(got, TupleFix):
            parts = [self.coerce(self.component(value, i), t) for i, t in enumerate(self._targets(got, want))]
            if isinstance(want, TupleFix):
                return self.tuple(parts)
            return self.sequence(parts, want)
        if is_sequence(got) and is_sequence(want):
            if isinstance(element(got), Never):
                return self.sequence((), want)
            if self.theory.sort(got) == self.theory.sort(want):
                return Val(value.term, want)
        if isinstance(got, (DictOf, MapView)) and isinstance(want, (DictOf, MapView)):
            if isinstance(got.key, Never):
                return self.dictionary((), (), want)
            if self.theory.sort(got) == self.theory.sort(want):
                return Val(value.term, want)
        if isinstance(got, SetOf) and isinstance(want, SetOf) and self.theory.sort(got) == self.theory.sort(want):
            return Val(value.term, want)
        raise Unsupported(f"`{show(got)}` as `{show(want)}`")

    def _targets(self, got: TupleFix, want: Ty) -> Sequence[Ty]:
        if isinstance(want, TupleFix) and len(want.items) == len(got.items):
            return want.items
        elem = element(want)
        if elem is None or not is_sequence(want):
            raise Unsupported(f"`{show(got)}` as `{show(want)}`")
        return [elem] * len(got.items)

    def cases(self, value: Val) -> list[tuple[Term, Val]]:
        """The members of a union, each with the test for it."""
        if not isinstance(value.ty, Union):
            return [(TRUE, value)]
        found: list[tuple[Term, Val]] = []
        for member in value.ty.members:
            name = runtime_class(member)
            found.append((self.theory.is_member(value.term, name), Val(self.theory.project(value.term, name), member)))
        return found

    def choose(self, cases: Sequence[tuple[Term, Val]], want: Ty) -> Val:
        """The value of the first case whose test holds. One of them does."""
        if not cases:
            raise Unsupported("a value of a type that has no members")
        *rest, (_, last) = cases
        term = self.coerce(last, want).term
        for test, value in reversed(rest):
            term = ite(test, self.coerce(value, want).term, term)
        return Val(term, want)

    def over(self, value: Val, accept: Callable[[Ty], bool], use: Callable[[Val], Val]) -> Val:
        """Apply an operation to the members of a union that support it. The checker has excluded the others."""
        cases = [(test, use(part)) for test, part in self.cases(value) if accept(part.ty)]
        if not cases:
            raise Unsupported(f"this operation on `{show(value.ty)}`")
        want: Ty = NEVER
        for _, result in cases:
            want = joined(want, result.ty)
        return self.choose(cases, want)

    # --- construction --------------------------------------------------------------------------------------

    def constant(self, value: int | bool | str | Member | None) -> Val:
        if isinstance(value, Member):
            ty = self.theory.module.enums[value.choice].ty
            sort = self.theory.sort(ty)
            return Val(app(f"{sort}.{value.name}", (), sort), ty)
        if value is None:
            return Val(self.theory.none(), NONE)
        if isinstance(value, bool):
            return Val(truth(value), BOOL)
        return Val(num(value), INT) if isinstance(value, int) else Val(self.theory.text(value), STR)

    def tuple(self, parts: Sequence[Val]) -> Val:
        ty = TupleFix(tuple(p.ty for p in parts))
        return Val(self.theory.new(self.theory.sort(ty), [p.term for p in parts]), ty)

    def sequence(self, parts: Sequence[Val], ty: Ty) -> Val:
        term = self.theory.nil(self.theory.sort(ty))
        for part in parts:
            term = self.theory.append(term, part.term)
        return Val(term, ty)

    def dictionary(self, keys: Sequence[Val], values: Sequence[Val], ty: DictOf | MapView) -> Val:
        term = self.theory.call(f"empty.{self.theory.sort(ty)}")
        for key, value in zip(keys, values, strict=True):
            term = self.theory.on("set", term, self.coerce(key, ty.key).term, self.coerce(value, ty.value).term)
        return Val(term, ty)

    def set(self, parts: Sequence[Val], ty: SetOf) -> Val:
        term = self.theory.call(f"void.{self.theory.sort(ty)}")
        for part in parts:
            term = self.theory.on("add", term, self.coerce(part, ty.elem).term)
        return Val(term, ty)

    def columns(self, table: Val) -> Sequence[Val]:
        """The keys and the values of a dictionary, as sequences."""
        assert isinstance(table.ty, (DictOf, MapView))
        return [Val(self.theory.on(what, table.term), TupleOf(ty)) for what, ty in (("keys", table.ty.key), ("values", table.ty.value))]

    def component(self, value: Val, index: int) -> Val:
        assert isinstance(value.ty, TupleFix)
        return Val(self.theory.part(value.term, index), value.ty.items[index])

    def field(self, value: Val, name: str) -> Val:
        def fields(ty: Ty) -> Sequence[tuple[str, Ty]]:
            module = self.theory.module
            found = module.records[ty.name].fields if isinstance(ty, Record) else \
                module.exceptions[ty.name].fields or () if isinstance(ty, Exc) else ()
            return [(f.name, f.ty) for f in found]

        def read(part: Val) -> Val:
            if isinstance(part.ty, Choice):
                each = self.theory.module.enums[part.ty.name].members.values()
                found = [(eq(part.term, self.constant(m).term), self.constant(m.name if name == "name" else m.value)) for m in each]
                return self.choose(found, found[0][1].ty)
            names = [n for n, _ in fields(part.ty)]
            index = names.index(name)
            self.theory.sort(part.ty)
            return Val(self.theory.part(part.term, index), fields(part.ty)[index][1])

        return self.over(value, lambda ty: isinstance(ty, Choice) or any(n == name for n, _ in fields(ty)), read)

    def character(self, point: Term) -> Val:
        return Val(self.theory.append(self.theory.nil(TEXT), point), STR)

    # --- comparison -----------------------------------------------------------------------------------------

    def equal(self, a: Val, b: Val, ordered: bool = False) -> Term:
        """`a == b`, or `same(a, b)` if `ordered`. Equality of sequences is stated so that the solver compares their elements."""
        try:
            want = joined(a.ty, b.ty)
        except Unsupported:
            want = b.ty if is_sequence(b.ty) and isinstance(element(a.ty), Never) else a.ty
        return self._same(self.coerce(a, want).term, self.coerce(b, want).term, want, 3, ordered)

    def _same(self, a: Term, b: Term, ty: Ty, depth: int, ordered: bool) -> Term:
        theory = self.theory
        if a == b:
            return TRUE
        if isinstance(ty, (DictOf, MapView)):
            if ordered:
                return and_((theory.on("same", a, b), theory.equal(theory.on("keys", a), theory.on("keys", b))))
            self.require_plain(ty.value)
            return theory.on("same", a, b)
        if a.sort in theory.elements:
            if not ordered:
                self.require_plain(ty)
            for arranged, row in (a, b), (b, a):
                if arranged.args and arranged.op.startswith("sorted") and arranged.args[-1] == row:
                    return theory.call(f"in_order.{arranged.op}", *arranged.args)
            x, y = theory.only_element(a), theory.only_element(b)
            return theory.equal(a, b) if x is None or y is None else eq(x, y)
        if a.sort in theory.sets:
            return theory.on("equal", a, b)
        items = ty.items if isinstance(ty, TupleFix) else \
            [f.ty for f in theory.module.records[ty.name].fields] if isinstance(ty, Record) else None
        if items is not None and depth > 0:
            return and_(self._same(theory.part(a, i), theory.part(b, i), t, depth - 1, ordered) for i, t in enumerate(items))
        if not ordered:
            self.require_plain(ty)
        return eq(a, b)

    def require_plain(self, ty: Ty) -> None:
        """`==` is equality in the model unless there is a dictionary somewhere inside. There, equality includes the order of the keys."""
        if holds_mapping(ty, self.theory.module):
            raise Unsupported(f"comparing values of type `{show(ty)}`, which contain dictionaries")

    def less(self, a: Val, b: Val, strict: bool) -> Term:
        if isinstance(a.ty, TupleFix) and isinstance(b.ty, TupleFix) and len(a.ty.items) != len(b.ty.items):
            sizes = len(a.ty.items), len(b.ty.items)
            return self._before(a, b, min(sizes), truth(sizes[0] < sizes[1]))
        want = joined(a.ty, b.ty)
        left, right = self.coerce(a, want), self.coerce(b, want)
        if isinstance(want, SetOf):
            inside = self.theory.on("subset", left.term, right.term)
            return and_((inside, not_(self.theory.on("equal", left.term, right.term)))) if strict else inside
        if want == INT:
            return compare("<" if strict else "<=", left.term, right.term)
        if want == STR:
            below = self.theory.on("lt", left.term, right.term)
            return below if strict else or_((below, eq(left.term, right.term)))
        if isinstance(want, TupleFix):
            return self._before(left, right, len(want.items), truth(not strict))
        raise Unsupported(f"the order of `{show(want)}`")

    def _before(self, a: Val, b: Val, count: int, result: Term) -> Term:
        """The order of two tuples by their first elements. `result`: what holds if these are equal."""
        for i in reversed(range(count)):
            x, y = self.component(a, i), self.component(b, i)
            result = or_((self.less(x, y, True), and_((self.equal(x, y), result))))
        return result
