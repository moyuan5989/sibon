"""The types of variables that start as `[]`, `{}`, `set()` or `None`, without an annotation.

What the function does with such a variable says what it is for: `out.append(1)`, `best = x`, `return out`. A trial check of the function, in which its
type is unknown, notes these uses. The check that counts then goes as if the variable had the annotation.
"""
from __future__ import annotations

import ast
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence

from sibon.tool.types.ty import (
    NONE, UNKNOWN, DequeOf, DictOf, ListOf, MapView, SeqView, SetOf, TupleFix, TupleOf, Ty, element, is_subtype, members, union,
)

ROUNDS = 4                                                         # of trials: the type of one variable can depend on that of another
_ADDS = {"append": ListOf, "appendleft": DequeOf, "add": SetOf, "insert": ListOf, "extend": ListOf, "__setitem__": ListOf,
         "%heappush": ListOf, "%insort_left": ListOf, "%insort_right": ListOf}


def _shape(start: ast.expr) -> type | None:
    """The class of an empty value, and None for `None`."""
    match start:
        case ast.List():
            return ListOf
        case ast.Tuple():
            return TupleOf
        case ast.Dict():
            return DictOf
        case ast.Call(ast.Name(name)):
            return DequeOf if name == "deque" else SetOf
        case _:
            return None


def _made(shape: type | None, elem: Ty) -> Ty:
    """A container of this class with such elements."""
    return UNKNOWN if shape is None or shape is DictOf else shape(elem)


def _known(ty: Ty) -> bool:
    match ty:
        case ListOf(e) | DequeOf(e) | TupleOf(e) | SetOf(e):
            return _known(e)
        case DictOf(key, value):
            return _known(key) and _known(value)
        case TupleFix(items):
            return all(map(_known, items))
        case _:
            return all(m != UNKNOWN for m in members(ty))


def _merged(types: Iterable[Ty]) -> Ty:
    """One type for what the uses show. They can leave parts open, as `rows.append([])` does."""
    seen = [t for t in dict.fromkeys(types) if t != UNKNOWN]
    if not seen:
        return UNKNOWN
    first = seen[0]
    if len(seen) > 1 and all(type(t) is type(first) for t in seen):
        if isinstance(first, DictOf):
            dicts = [t for t in seen if isinstance(t, DictOf)]
            return DictOf(_merged(t.key for t in dicts), _merged(t.value for t in dicts))
        if isinstance(first, (ListOf, DequeOf, SetOf, TupleOf)):
            return _made(type(first), _merged(element(t) or UNKNOWN for t in seen))
        if isinstance(first, TupleFix) and len({len(t.items) for t in seen if isinstance(t, TupleFix)}) == 1:
            return TupleFix(tuple(_merged(parts) for parts in zip(*(t.items for t in seen if isinstance(t, TupleFix)), strict=True)))
    widest = next((t for t in seen if all(is_subtype(u, t) for u in seen)), None)
    if widest is not None:
        return widest
    other = [t for t in seen if t != NONE]
    if len(other) < len(seen):
        inner = _merged(other)
        return union((inner, NONE)) if inner != UNKNOWN else UNKNOWN
    return UNKNOWN


class Starts:
    """The empty variables of a function: the types that are known, and in a trial what the uses of the others show."""

    def __init__(self, shapes: Mapping[str, type | None], known: Mapping[str, Ty]) -> None:
        self.known = known
        self.shapes = {n: s for n, s in shapes.items() if n not in known}
        self.uses: dict[str, list[Ty]] = {n: [] for n in self.shapes}
        self.wanted: dict[str, list[Ty]] = {n: [] for n in self.shapes}         # by `return` and by parameters

    def is_open(self, expr: ast.expr) -> bool:
        return isinstance(expr, ast.Name) and expr.id in self.shapes

    def holds(self, place: ast.expr, ty: Ty, infer: Callable[[ast.expr], Ty]) -> None:
        """`place` has a value of this type."""
        match place:
            case ast.Name(name) if name in self.shapes:
                self.uses[name].append(ty)
            case ast.Subscript(ast.Name(name), key) | ast.Call(ast.Attribute(ast.Name(name), "setdefault" | "get"), [key, _]) if name in self.shapes:
                self.uses[name].append(DictOf(infer(key), ty) if self.shapes[name] is DictOf else _made(self.shapes[name], ty))
            case _:
                pass

    def called(self, place: ast.expr, method: str, args: Sequence[ast.expr], infer: Callable[[ast.expr], Ty], each: Callable[[ast.expr], Ty]) -> None:
        """`place.method(args)`"""
        shape = self.shapes.get(place.id) if isinstance(place, ast.Name) else None
        if shape is DictOf and method in ("setdefault", "get", "pop") and len(args) == 2:
            self.holds(place, DictOf(infer(args[0]), infer(args[1])), infer)
        elif method == "update" and args and shape in (SetOf, DictOf):
            self.holds(place, SetOf(each(args[0])) if shape is SetOf else infer(args[0]), infer)
        elif method in _ADDS and args:
            last = args[-1] if method in ("insert", "__setitem__") else args[0]
            ty = each(last) if method in ("extend", "__setitem__") else infer(last)
            self.holds(place, _made(shape or _ADDS[method], ty), infer)

    def grows(self, place: ast.expr, value: ast.expr, infer: Callable[[ast.expr], Ty], each: Callable[[ast.expr], Ty]) -> None:
        """`place += value`, or `|=`"""
        shape = self.shapes.get(place.id) if isinstance(place, ast.Name) else None
        if shape in (ListOf, DequeOf, SetOf, TupleOf):
            self.holds(place, _made(shape, each(value)), infer)
        elif shape is DictOf or not isinstance(place, ast.Name):
            self.holds(place, infer(value), infer)

    def wants(self, name: str, ty: Ty) -> None:
        """The value goes to a place of this type."""
        for m in members(ty):
            match m:
                case SeqView(elem):
                    self.wanted[name].append(_made(self.shapes[name], elem))
                case MapView(key, value):
                    self.wanted[name].append(DictOf(key, value))
                case _:
                    self.wanted[name].append(m)

    def found(self) -> dict[str, Ty]:
        """The types that follow."""
        found: dict[str, Ty] = {}
        for name, shape in self.shapes.items():
            for seen in (self.uses[name], self.wanted[name]):
                ty = _merged([*seen, NONE] if shape is None else [t for t in seen if type(t) is shape])
                if _known(ty) and ty != NONE:
                    found[name] = ty
                    break
        return found


def empty_variables(body: Iterable[ast.stmt], is_start: Callable[[ast.expr], bool]) -> dict[str, type | None]:
    """The variables to which statements assign an empty value, with its class."""
    def pairs(target: ast.expr, value: ast.expr) -> Iterator[tuple[ast.expr, ast.expr]]:
        if isinstance(target, ast.Tuple) and isinstance(value, ast.Tuple) and len(target.elts) == len(value.elts):
            yield from zip(target.elts, value.elts)
        else:
            yield target, value

    found: dict[str, type | None] = {}
    for stmt in (n for s in body for n in ast.walk(s) if isinstance(n, ast.Assign)):
        for target, value in pairs(stmt.targets[0], stmt.value):
            if isinstance(target, ast.Name) and target.id != "_" and is_start(value):
                found[target.id] = found.get(target.id) or _shape(value)
    return found

