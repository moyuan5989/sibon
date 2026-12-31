"""Static types of the M1 subset and the judgements on them."""
from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Prim:
    name: str                       # "int", "bool", "str" or "None"


@dataclass(frozen=True, slots=True)
class TupleOf:
    """`tuple[elem, ...]`"""
    elem: Ty


@dataclass(frozen=True, slots=True)
class TupleFix:
    """`tuple[a, b]`"""
    items: tuple[Ty, ...]


@dataclass(frozen=True, slots=True)
class ListOf:
    elem: Ty


@dataclass(frozen=True, slots=True)
class DequeOf:
    """`deque[elem]`. Later stages see a list."""
    elem: Ty


@dataclass(frozen=True, slots=True)
class DictOf:
    """`dict[key, value]`, or `defaultdict[key, value]`, whose default is the empty value or zero of the type `value`."""
    key: Ty
    value: Ty
    filling: bool = False


@dataclass(frozen=True, slots=True)
class SetOf:
    """`set[elem]`, or `frozenset[elem]`. Its order is never observable."""
    elem: Ty
    frozen: bool = False

    @property
    def name(self) -> str:
        return "frozenset" if self.frozen else "set"


@dataclass(frozen=True, slots=True)
class Record:
    """A dataclass. A generic one has a name for each choice of its type arguments, and its own for its parameters."""
    name: str
    mutable: bool = False
    args: tuple[Ty, ...] = ()
    params: tuple[Var, ...] = ()

    @property
    def cls(self) -> str:
        """The class that Python knows."""
        return self.name.partition("[")[0]

    def of(self, args: tuple[Ty, ...]) -> Record:
        return Record(self.cls if args == self.params else instance_name(self.cls, args), self.mutable, args, self.params)


@dataclass(frozen=True, slots=True)
class Choice:
    """An `Enum` class with the names of its members."""
    name: str
    options: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Member:
    """A member of an `Enum` class, as a constant."""
    choice: str
    name: str
    value: int | str


@dataclass(frozen=True, slots=True)
class Union:
    """At least two members, none of them a union. Build it with `union`."""
    members: tuple[Ty, ...]


@dataclass(frozen=True, slots=True)
class SeqView:
    """`Sequence[elem]`: a read-only parameter type."""
    elem: Ty


@dataclass(frozen=True, slots=True)
class MapView:
    """`Mapping[key, value]`: a read-only parameter type."""
    key: Ty
    value: Ty


@dataclass(frozen=True, slots=True)
class Fn:
    """`Callable[[params], result]`: a parameter type."""
    params: tuple[Ty, ...]
    result: Ty


@dataclass(frozen=True, slots=True)
class Cap:
    """A `Capability` class: a parameter type. What its methods do and return is not determined by their arguments."""
    name: str


@dataclass(frozen=True, slots=True)
class Exc:
    """The object bound by `except E as e`."""
    name: str


@dataclass(frozen=True, slots=True)
class Var:
    """A type parameter of a generic function. It stands for any one type of values."""
    owner: str
    name: str


@dataclass(frozen=True, slots=True)
class New:
    """`UserId = NewType("UserId", int)`: a value of the base that is not mixed up with others. Later stages see the base."""
    name: str
    base: Prim


@dataclass(frozen=True, slots=True)
class Never:
    """No value: the subject after every case has been covered."""


@dataclass(frozen=True, slots=True)
class Unknown:
    """The type of an expression that already has a diagnostic. It fits everywhere."""


type Ty = (Prim | TupleOf | TupleFix | ListOf | DequeOf | DictOf | SetOf | Record | Choice | Union | SeqView | MapView | Fn | Cap | Exc | Var
           | New | Never | Unknown)

INT = Prim("int")
BOOL = Prim("bool")
STR = Prim("str")
NONE = Prim("None")
NEVER = Never()
UNKNOWN = Unknown()


def members(ty: Ty) -> tuple[Ty, ...]:
    if isinstance(ty, Union):
        return ty.members
    return () if isinstance(ty, Never) else (ty,)


def has_capability(ty: Ty) -> bool:
    return any(isinstance(m, Cap) or isinstance(m, TupleFix) and any(map(has_capability, m.items)) for m in members(ty))


def union(parts: Iterable[Ty]) -> Ty:
    """The union of `parts`, flattened and without repetitions. Unknown absorbs the rest."""
    flat: list[Ty] = []
    for part in parts:
        for member in members(part):
            if member not in flat:
                flat.append(member)
    if UNKNOWN in flat:
        return UNKNOWN
    if not flat:
        return NEVER
    return flat[0] if len(flat) == 1 else Union(tuple(flat))


def plain(ty: Ty) -> Ty:
    """What the operations on a value see."""
    return ty.base if isinstance(ty, New) else ty


def without(ty: Ty, removed: Iterable[Ty]) -> Ty:
    gone = tuple(removed)
    return union(m for m in members(ty) if m not in gone)


def runtime_class(ty: Ty) -> str:
    """The class `isinstance` sees. Only meaningful for a non-union type of values."""
    match ty:
        case Prim(name):
            return name
        case TupleOf() | TupleFix():
            return "tuple"
        case ListOf():
            return "list"
        case DequeOf():
            return "deque"
        case DictOf():
            return "dict"
        case SetOf():
            return ty.name
        case Record():
            return ty.cls
        case Cap(name) | Exc(name) | Choice(name) | Var(_, name):
            return name
        case New(_, Prim(name)):
            return name
        case _:
            return "?"


_EQUAL_ACROSS = ({"int", "bool"}, {"set", "frozenset"}, {"list", "deque"})


def confusable(a: Ty, b: Ty) -> bool:
    """Whether a value of one type can equal one of the other for Python and not for a proof, or the other way round, as `1 == True` and `[] == deque()`."""
    a, b = plain(a), plain(b)
    if same(a, b) or NONE in (a, b) or isinstance(a, TupleFix) and isinstance(b, TupleFix) and len(a.items) != len(b.items):
        return False
    one, other = runtime_class(a), runtime_class(b)
    return one == other or {one, other} in _EQUAL_ACROSS or Var in (type(a), type(b))


def indistinguishable(parts: Iterable[Ty]) -> tuple[Ty, Ty] | None:
    """Two members that `isinstance` cannot tell apart, if there are any (S405)."""
    seen: dict[str, Ty] = {}
    for part in parts:
        if isinstance(part, Unknown):
            continue
        name = runtime_class(part)
        other = next((t for t in seen.values() if t != NONE and (isinstance(t, Var) or isinstance(part, Var))), None)
        if other is not None and part != NONE:
            return other, part
        clash = seen.get(name) or next((seen[n] for n in seen if {n, name} in _EQUAL_ACROSS), None)
        if clash is not None:
            return clash, part
        seen[name] = part
    return None


def is_value(ty: Ty) -> bool:
    """`val`: deeply immutable, so it can be shared."""
    match ty:
        case Prim() | Choice() | Var() | New() | Never() | Unknown():
            return True
        case Record(_, mutable):
            return not mutable
        case SetOf(_, frozen):
            return frozen
        case TupleOf(elem):
            return is_value(elem)
        case TupleFix(items):
            return all(is_value(t) for t in items)
        case Union(parts):
            return all(is_value(t) for t in parts)
        case _:
            return False


def begins(ty: Ty, whole: Ty) -> bool:
    """Whether `(a,)` can be compared with `(a, b, c)`: the shorter tuple comes before the longer ones that begin with it."""
    return isinstance(ty, TupleFix) and isinstance(whole, TupleFix) and len(ty.items) < len(whole.items) \
        and is_ordered(ty) and is_ordered(whole) and all(map(same, ty.items, whole.items))


def is_ordered(ty: Ty) -> bool:
    """`ord`: `<` is defined."""
    match ty:
        case Prim(name):
            return name in ("int", "str")
        case TupleFix(items):
            return all(is_ordered(t) for t in items)
        case New(_, prim):
            return is_ordered(prim)
        case Unknown() | Never():
            return True
        case _:
            return False


def has_equality(ty: Ty) -> bool:
    """`eq`: `==` compares model values."""
    return not isinstance(ty, (SeqView, Fn, Cap, Exc))


def is_subtype(ty: Ty, target: Ty) -> bool:
    """Injection into a union, and fixed tuples into variadic ones. There is no other depth subtyping."""
    if ty == target or isinstance(ty, (Unknown, Never)) or isinstance(target, Unknown):
        return True
    if isinstance(ty, Union):
        return all(is_subtype(m, target) for m in ty.members)
    if isinstance(target, Union):
        return any(is_subtype(ty, m) for m in target.members)
    if isinstance(ty, TupleFix) and isinstance(target, TupleOf):
        return all(t == target.elem or isinstance(t, Unknown) for t in ty.items)
    return same(ty, target) or isinstance(ty, New) and ty.base == target


def same(a: Ty, b: Ty) -> bool:
    """Equality up to Unknown parts."""
    match a, b:
        case (Unknown(), _) | (_, Unknown()):
            return True
        case (TupleOf(x), TupleOf(y)) | (ListOf(x), ListOf(y)) | (DequeOf(x), DequeOf(y)) | (SeqView(x), SeqView(y)):
            return same(x, y)
        case SetOf(x, frozen), SetOf(y, other):
            return frozen == other and same(x, y)
        case DictOf(k, v, filling), DictOf(l, w, other):
            return filling == other and same(k, l) and same(v, w)
        case MapView(k, v), MapView(l, w):
            return same(k, l) and same(v, w)
        case TupleFix(xs), TupleFix(ys):
            return len(xs) == len(ys) and all(same(x, y) for x, y in zip(xs, ys, strict=True))
        case Union(xs), Union(ys):
            return len(xs) == len(ys) and all(any(same(x, y) for y in ys) for x in xs)
        case Fn(xs, x), Fn(ys, y):
            return len(xs) == len(ys) and all(same(p, q) for p, q in zip(xs, ys, strict=True)) and same(x, y)
        case _:
            return a == b


def factory(ty: Ty) -> str | None:
    """What makes the default of a `defaultdict` with values of a type."""
    match ty:
        case Prim(name) if ty in (INT, STR, BOOL):
            return name
        case ListOf() | DequeOf():
            return runtime_class(ty)
        case DictOf(filling=False):
            return "dict"
        case SetOf(frozen=False):
            return "set"
        case _:
            return None


def unfilled(ty: Ty) -> Ty:
    """What a `defaultdict` is compared as."""
    return DictOf(ty.key, ty.value) if isinstance(ty, DictOf) else ty


def fits_argument(ty: Ty, param: Ty) -> bool:
    """Subtyping, plus the read-only parameter types."""
    match ty, param:
        case (ListOf(x) | TupleOf(x)), SeqView(y):
            return same(x, y)
        case TupleFix(items), SeqView(y):
            return all(same(x, y) for x in items)
        case DictOf(k, v, False), MapView(l, w):
            return same(k, l) and same(v, w)
        case _:
            return is_subtype(ty, param)


def read_only(ty: Ty) -> Ty:
    """The type of a list or a dictionary that nothing changes any more."""
    match ty:
        case ListOf(elem):
            return SeqView(elem)
        case DictOf(key, value):
            return MapView(key, value)
        case _:
            return ty


def element(ty: Ty) -> Ty | None:
    """The type of the elements a `for` loop sees, or None if the type cannot be iterated."""
    match ty:
        case ListOf(elem) | DequeOf(elem) | TupleOf(elem) | SeqView(elem) | SetOf(elem):
            return elem
        case TupleFix(items):
            return items[0] if all(same(t, items[0]) for t in items) else None
        case DictOf(key, _) | MapView(key, _):
            return key
        case Prim("str") | New(_, Prim("str")):
            return STR
        case Unknown():
            return UNKNOWN
        case _:
            return None


def show(ty: Ty, qualified: bool = False) -> str:
    """The type as it is written. `qualified`: type parameters with the name of their function or class."""
    def of(part: Ty) -> str:
        return show(part, qualified)

    match ty:
        case Var(owner, name) if qualified:
            return f"{owner}.{name}"
        case Record(args=args) if args:
            return f"{ty.cls}[{', '.join(map(of, args))}]"
        case Prim(name) | Record(name) | Cap(name) | Exc(name) | Choice(name) | Var(_, name) | New(name):
            return name
        case TupleOf(elem):
            return f"tuple[{of(elem)}, ...]"
        case TupleFix(items):
            return f"tuple[{', '.join(of(t) for t in items)}]"
        case ListOf(elem) | DequeOf(elem):
            return f"{runtime_class(ty)}[{of(elem)}]"
        case SetOf(elem):
            return f"{ty.name}[{of(elem)}]"
        case DictOf(key, value):
            return f"{'default' if ty.filling else ''}dict[{of(key)}, {of(value)}]"
        case Union(parts):
            return " | ".join(of(t) for t in parts)
        case SeqView(elem):
            return f"Sequence[{of(elem)}]"
        case MapView(key, value):
            return f"Mapping[{of(key)}, {of(value)}]"
        case Fn(params, result):
            return f"Callable[[{', '.join(of(t) for t in params)}], {of(result)}]"
        case Never():
            return "Never"
        case Unknown():
            return "?"


def substitute(ty: Ty, bindings: Mapping[Var, Ty]) -> Ty:
    """The type with other types in the place of its parameters."""
    def simple(part: Ty) -> Ty:
        if isinstance(part, Record) and part.args:
            args = tuple(substitute(a, bindings) for a in part.args)
            return UNKNOWN if UNKNOWN in args else part.of(args)
        return bindings.get(part, part) if isinstance(part, Var) else part

    return rebuilt(ty, simple)


def instance_name(name: str, types: Sequence[Ty]) -> str:
    """The name of a generic function or class for some types."""
    shown = ", ".join(show(t, qualified=True) for t in types)
    return f"{name}[{shown.replace(' | ', ' or ')}]"            # the solver has no names with a bar


def erased(ty: Ty) -> Ty:
    """The type for the later stages, without the names that `NewType` gives. No `defaultdict` and no `deque` is left in the program either."""
    return rebuilt(ty, plain, exact=False)


def rebuilt(ty: Ty, simple: Callable[[Ty], Ty], exact: bool = True) -> Ty:
    """The type with other types in the place of the ones that have no parts. `exact`: a `defaultdict` and a `deque` stay what they are."""
    def of(part: Ty) -> Ty:
        return rebuilt(part, simple, exact)

    match ty:
        case TupleOf(elem):
            return TupleOf(of(elem))
        case ListOf(elem):
            return ListOf(of(elem))
        case DequeOf(elem):
            return DequeOf(of(elem)) if exact else ListOf(of(elem))
        case SeqView(elem):
            return SeqView(of(elem))
        case SetOf(elem, frozen):
            return SetOf(of(elem), frozen)
        case DictOf(key, value):
            return DictOf(of(key), of(value), exact and ty.filling)
        case MapView(key, value):
            return MapView(of(key), of(value))
        case TupleFix(items):
            return TupleFix(tuple(map(of, items)))
        case Union(parts):
            return union(map(of, parts))
        case Fn(params, result):
            return Fn(tuple(map(of, params)), of(result))
        case _:
            return simple(ty)


def parameters(ty: Ty) -> frozenset[Var]:
    """The type parameters that occur in a type."""
    match ty:
        case Var():
            return frozenset({ty})
        case TupleOf(elem) | ListOf(elem) | DequeOf(elem) | SeqView(elem) | SetOf(elem):
            return parameters(elem)
        case DictOf(key, value) | MapView(key, value):
            return parameters(key) | parameters(value)
        case TupleFix(parts) | Union(parts) | Record(args=parts):
            return frozenset(v for p in parts for v in parameters(p))
        case Fn(params, result):
            return frozenset(v for p in (*params, result) for v in parameters(p))
        case _:
            return frozenset()


class Solution:
    """What the type parameters of a function stand for in one call."""

    def __init__(self) -> None:
        self.exact: dict[Var, Ty] = {}
        self.parts: dict[Var, list[Ty]] = {}                    # types of values that the parameter includes

    def bindings(self) -> dict[Var, Ty]:
        return {v: union(parts) for v, parts in self.parts.items()} | self.exact

    def match(self, pattern: Ty, ty: Ty, exact: bool = False) -> None:
        """Learn from a value of type `ty` where the function expects `pattern`. `exact`: inside a container."""
        match pattern, ty:
            case _, Unknown() | Never():
                pass
            case Var(), _:
                if exact and not _has_unknown(ty):
                    self.exact.setdefault(pattern, ty)
                elif not _has_unknown(ty):
                    self.parts.setdefault(pattern, []).append(ty)
            case Record(args=ps), Record(args=ts) if ps and pattern.params == ty.params:
                for p, t in zip(ps, ts, strict=True):
                    self.match(p, t, exact=True)
            case (ListOf(p), ListOf(t)) | (DequeOf(p), DequeOf(t)) | (SetOf(p), SetOf(t)) | (TupleOf(p), TupleOf(t)) \
                    | (SeqView(p), ListOf(t) | TupleOf(t) | SeqView(t)):
                self.match(p, t, exact=True)
            case (TupleOf(p) | SeqView(p)), TupleFix(items):
                for item in items:
                    self.match(p, item)
            case (DictOf(k, v), DictOf(l, w)) | (MapView(k, v), DictOf(l, w) | MapView(l, w)):
                self.match(k, l, exact=True)
                self.match(v, w, exact=True)
            case TupleFix(ps), TupleFix(ts) if len(ps) == len(ts):
                for p, t in zip(ps, ts, strict=True):
                    self.match(p, t, exact)
            case Union(ps), _:
                rest = [m for m in members(ty) if m not in ps or parameters(m)]
                for p in ps:
                    for t in rest if not isinstance(p, Var) else [union(rest)] if rest else ():
                        self.match(p, t, exact)
            case Fn(ps, p), Fn(ts, t) if len(ps) == len(ts):
                for x, y in zip((*ps, p), (*ts, t), strict=True):
                    self.match(x, y)
            case _:
                pass


def _has_unknown(ty: Ty) -> bool:
    return show(ty) != show(ty).replace("?", "") or isinstance(ty, Never)
