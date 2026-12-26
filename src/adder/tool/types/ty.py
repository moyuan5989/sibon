"""Static types of the M1 subset and the judgements on them (docs/spec/m1.md, section 2)."""
from __future__ import annotations

from collections.abc import Iterable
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
class DictOf:
    key: Ty
    value: Ty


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
    """A dataclass, identified by name within its module."""
    name: str
    mutable: bool = False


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
class Exc:
    """The object bound by `except E as e`."""
    name: str


@dataclass(frozen=True, slots=True)
class Never:
    """No value: the subject after every case has been covered."""


@dataclass(frozen=True, slots=True)
class Unknown:
    """The type of an expression that already has a diagnostic. It fits everywhere."""


type Ty = (Prim | TupleOf | TupleFix | ListOf | DictOf | SetOf | Record | Choice | Union | SeqView | MapView | Fn | Exc | Never
           | Unknown)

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
        case DictOf():
            return "dict"
        case SetOf():
            return ty.name
        case Record(name) | Exc(name) | Choice(name):
            return name
        case _:
            return "?"


def indistinguishable(parts: Iterable[Ty]) -> tuple[Ty, Ty] | None:
    """Two members that `isinstance` cannot tell apart, if there are any (S405)."""
    seen: dict[str, Ty] = {}
    for part in parts:
        if isinstance(part, Unknown):
            continue
        name = runtime_class(part)
        clash = seen.get(name) or seen.get({"int": "bool", "bool": "int"}.get(name, ""))
        if clash is not None:
            return clash, part
        seen[name] = part
    return None


def is_value(ty: Ty) -> bool:
    """`val`: deeply immutable, so it can be shared."""
    match ty:
        case Prim() | Choice() | Never() | Unknown():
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


def is_ordered(ty: Ty) -> bool:
    """`ord`: `<` is defined."""
    match ty:
        case Prim(name):
            return name in ("int", "str")
        case TupleFix(items):
            return all(is_ordered(t) for t in items)
        case Unknown() | Never():
            return True
        case _:
            return False


def has_equality(ty: Ty) -> bool:
    """`eq`: `==` compares model values."""
    return not isinstance(ty, (SeqView, Fn, Exc))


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
    return same(ty, target)


def same(a: Ty, b: Ty) -> bool:
    """Equality up to Unknown parts."""
    match a, b:
        case (Unknown(), _) | (_, Unknown()):
            return True
        case (TupleOf(x), TupleOf(y)) | (ListOf(x), ListOf(y)) | (SeqView(x), SeqView(y)):
            return same(x, y)
        case SetOf(x, frozen), SetOf(y, other):
            return frozen == other and same(x, y)
        case (DictOf(k, v), DictOf(l, w)) | (MapView(k, v), MapView(l, w)):
            return same(k, l) and same(v, w)
        case TupleFix(xs), TupleFix(ys):
            return len(xs) == len(ys) and all(same(x, y) for x, y in zip(xs, ys, strict=True))
        case Union(xs), Union(ys):
            return len(xs) == len(ys) and all(any(same(x, y) for y in ys) for x in xs)
        case Fn(xs, x), Fn(ys, y):
            return len(xs) == len(ys) and all(same(p, q) for p, q in zip(xs, ys, strict=True)) and same(x, y)
        case _:
            return a == b


def fits_argument(ty: Ty, param: Ty) -> bool:
    """Subtyping, plus the read-only parameter types."""
    match ty, param:
        case (ListOf(x) | TupleOf(x)), SeqView(y):
            return same(x, y)
        case TupleFix(items), SeqView(y):
            return all(same(x, y) for x in items)
        case DictOf(k, v), MapView(l, w):
            return same(k, l) and same(v, w)
        case _:
            return is_subtype(ty, param)


def element(ty: Ty) -> Ty | None:
    """The type of the elements a `for` loop sees, or None if the type cannot be iterated."""
    match ty:
        case ListOf(elem) | TupleOf(elem) | SeqView(elem) | SetOf(elem):
            return elem
        case TupleFix(items):
            return items[0] if all(same(t, items[0]) for t in items) else None
        case DictOf(key, _) | MapView(key, _):
            return key
        case Prim("str"):
            return STR
        case Unknown():
            return UNKNOWN
        case _:
            return None


def show(ty: Ty) -> str:
    match ty:
        case Prim(name) | Record(name) | Exc(name) | Choice(name):
            return name
        case TupleOf(elem):
            return f"tuple[{show(elem)}, ...]"
        case TupleFix(items):
            return f"tuple[{', '.join(show(t) for t in items)}]"
        case ListOf(elem):
            return f"list[{show(elem)}]"
        case SetOf(elem):
            return f"{ty.name}[{show(elem)}]"
        case DictOf(key, value):
            return f"dict[{show(key)}, {show(value)}]"
        case Union(parts):
            return " | ".join(show(t) for t in parts)
        case SeqView(elem):
            return f"Sequence[{show(elem)}]"
        case MapView(key, value):
            return f"Mapping[{show(key)}, {show(value)}]"
        case Fn(params, result):
            return f"Callable[[{', '.join(show(t) for t in params)}], {show(result)}]"
        case Never():
            return "Never"
        case Unknown():
            return "?"
