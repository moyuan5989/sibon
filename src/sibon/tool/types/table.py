"""Methods and functions of the builtin types.

An operation that is not listed does not exist in the subset. A test compares the names here with the
tables in the specification.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from sibon.tool.surface.names import CHANGING
from sibon.tool.types.ty import (
    BOOL, INT, NONE, STR, DequeOf, DictOf, ListOf, MapView, Prim, SeqView, SetOf, TupleFix, TupleOf, Ty, element, is_value, plain, union,
)

type Kind = Literal["value", "iterable", "key"]


@dataclass(frozen=True, slots=True)
class Param:
    """`iterable` accepts any iterable form with elements `ty`; `key` a function of one `ty`."""
    ty: Ty
    kind: Kind = "value"
    name: str | None = None         # set for a parameter that may only be given by keyword
    optional: bool = False


@dataclass(frozen=True, slots=True)
class Method:
    params: tuple[Param, ...]
    result: Ty
    procedure: bool = False         # P: changes the receiver
    copies: bool = False            # V: elements must be values
    partial: bool = False           # fails for some arguments of the declared types
    accepts_none: bool = False      # the optional last argument may be None, which then joins the result


FUNCTIONS = frozenset({
    "len", "abs", "divmod", "min", "max", "sum", "all", "any", "sorted", "list", "deque", "tuple", "dict", "defaultdict", "set", "frozenset", "range",
    "enumerate", "zip", "reversed", "int", "str", "ord", "chr", "isinstance", "clone", "trace", "assert_never",
    "replace", "bisect", "bisect_left", "bisect_right", *CHANGING,
})
ITERATOR_FUNCTIONS = frozenset({"range", "enumerate", "zip", "reversed"})
ITERATOR_METHODS = frozenset({"keys", "values", "items"})

# Builtin functions of one argument that can be passed as a function value, for arguments on which they cannot fail.
UNARY = frozenset({"len", "abs", "int", "str"})

_BOUND = Param(union((INT, NONE)))              # of a slice
_REVERSE = Param(BOOL, name="reverse", optional=True)


def _count_index(elem: Ty) -> dict[str, Method]:
    return {"count": Method((Param(elem),), INT), "index": Method((Param(elem),), INT, partial=True)}


def _list_methods(ty: ListOf | DequeOf) -> dict[str, Method]:
    elem = ty.elem
    return _count_index(elem) | {
        "append": Method((Param(elem),), NONE, procedure=True),
        "extend": Method((Param(elem, "iterable"),), NONE, procedure=True, copies=True),
        "insert": Method((Param(INT), Param(elem)), NONE, procedure=True),
        "pop": Method((Param(INT, optional=True),), elem, procedure=True),
        "remove": Method((Param(elem),), NONE, procedure=True),
        "__delitem__": Method((Param(INT),), NONE, procedure=True),
        "clear": Method((), NONE, procedure=True),
        "reverse": Method((), NONE, procedure=True),
        "sort": Method((Param(elem, "key", name="key", optional=True), _REVERSE), NONE, procedure=True),
        "copy": Method((), ty, copies=True),
        "%cut": Method((_BOUND, _BOUND), NONE, procedure=True),                                                         # del xs[a:b]
        "%paste": Method((Param(elem, "iterable"), _BOUND, _BOUND), NONE, procedure=True, copies=True),                 # xs[a:b] = ys
        "%insort_left": Method((Param(elem),), NONE, procedure=True),
        "%insort_right": Method((Param(elem),), NONE, procedure=True),
        "%heappush": Method((Param(elem),), NONE, procedure=True),
        "%heappop": Method((), elem, procedure=True),
        "%heapify": Method((), NONE, procedure=True),
    }


def _deque_methods(ty: DequeOf) -> dict[str, Method]:
    same = {name: method for name, method in _list_methods(ty).items() if name != "sort" and not name.startswith("%")}
    return same | {"pop": Method((), ty.elem, procedure=True), "popleft": Method((), ty.elem, procedure=True),
                   "appendleft": Method((Param(ty.elem),), NONE, procedure=True)}


def _map_methods(key: Ty, value: Ty) -> dict[str, Method]:
    return {
        "get": Method((Param(key), Param(value, optional=True)), union((value, NONE)), copies=True,
                      accepts_none=True),
        "keys": Method((), TupleOf(key)),
        "values": Method((), TupleOf(value)),
        "items": Method((), TupleOf(TupleFix((key, value)))),
    }


def _dict_methods(ty: DictOf) -> dict[str, Method]:
    key, value = ty.key, ty.value
    return _map_methods(key, value) | {
        "copy": Method((), ty, copies=True),
        "pop": Method((Param(key), Param(value, optional=True)), value, procedure=True, accepts_none=True),
        "__delitem__": Method((Param(key),), NONE, procedure=True),
        "setdefault": Method((Param(key), Param(value)), value, procedure=True, copies=True),
        "update": Method((Param(MapView(key, value)),), NONE, procedure=True, copies=True),
        "clear": Method((), NONE, procedure=True),
    }


def _set_methods(ty: SetOf) -> dict[str, Method]:
    others = (Param(ty.elem, "iterable"),)
    found = {name: Method(others, ty) for name in ("union", "intersection", "difference", "symmetric_difference")} \
        | {name: Method(others, BOOL) for name in ("issubset", "issuperset", "isdisjoint")} | {"copy": Method((), ty)}
    if ty.frozen:
        return found
    one = (Param(ty.elem),)
    return found | {name: Method(one, NONE, procedure=True) for name in ("add", "discard", "remove")} | {
        "update": Method(others, NONE, procedure=True), "clear": Method((), NONE, procedure=True)}


_TEXT = Param(STR)
_OPTIONAL_INT = Param(INT, optional=True)
_SEARCH = (_TEXT, _OPTIONAL_INT, _OPTIONAL_INT)
_CHARS = Param(STR, optional=True)

STR_METHODS: dict[str, Method] = {
    **{name: Method(_SEARCH, BOOL) for name in ("startswith", "endswith")},
    **{name: Method(_SEARCH, INT) for name in ("find", "rfind", "count")},
    **{name: Method(_SEARCH, INT, partial=True) for name in ("index", "rindex")},
    **{name: Method((_TEXT,), STR) for name in ("removeprefix", "removesuffix")},
    **{name: Method((_CHARS,), STR) for name in ("strip", "lstrip", "rstrip")},
    **{name: Method((), STR) for name in ("upper", "lower", "capitalize", "title", "swapcase", "casefold")},
    **{name: Method((), BOOL) for name in ("isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower")},
    **{name: Method((), BOOL) for name in ("isascii", "isdecimal", "isnumeric", "isidentifier")},
    **{name: Method((Param(INT), _CHARS), STR, partial=True) for name in ("ljust", "rjust", "center")},
    "zfill": Method((Param(INT),), STR, partial=True),
    **{name: Method((_TEXT,), TupleFix((STR, STR, STR)), partial=True) for name in ("partition", "rpartition")},
    "splitlines": Method((), ListOf(STR)),
    "join": Method((Param(STR, "iterable"),), STR),
    **{name: Method((_CHARS, _OPTIONAL_INT), ListOf(STR)) for name in ("split", "rsplit")},
    "replace": Method((_TEXT, _TEXT, _OPTIONAL_INT), STR, partial=True),
}


def methods(ty: Ty) -> dict[str, Method]:
    """The methods of a builtin type. Records are not handled here."""
    match plain(ty):
        case ListOf() as ty:
            return _list_methods(ty)
        case DequeOf() as ty:
            return _deque_methods(ty)
        case DictOf() as ty:
            return _dict_methods(ty)
        case SetOf() as ty:
            return _set_methods(ty)
        case TupleOf() | TupleFix() | SeqView() as ty:
            elem = element(ty)
            return {} if elem is None else _count_index(elem)
        case MapView(key, value):
            return _map_methods(key, value)
        case Prim("str"):
            return STR_METHODS
        case _:
            return {}


def copy_is_safe(ty: Ty) -> bool:
    """Whether an operation that copies elements of `ty` creates no second reference to a mutable value (S425)."""
    match ty:
        case ListOf(elem) | DequeOf(elem) | TupleOf(elem) | SeqView(elem):
            return is_value(elem)
        case DictOf(_, value) | MapView(_, value):
            return is_value(value)
        case TupleFix(items):
            return all(is_value(t) for t in items)
        case _:
            return True
