"""Python values of an annotation: whether a value conforms to it, all values of a size, and random values."""
from __future__ import annotations

import dataclasses
import random
import types
import typing
from collections.abc import Callable, Iterator, Mapping, Sequence
from functools import cache
from itertools import product
from typing import Any

import annotated_types

LETTERS = "ab0"
MORE_LETTERS = "ab0 é"
DEPTH = 6                                       # of random values


class NoValues(Exception):
    """There is no way to make values of this annotation."""


def _resolved(hint: Any) -> Any:
    """Without aliases, `Mut`, `Own` and the read-only names of the containers."""
    while True:
        origin, args = typing.get_origin(hint), typing.get_args(hint)
        if isinstance(hint, typing.TypeAliasType):
            hint = hint.__value__
        elif isinstance(origin, typing.TypeAliasType):
            hint = args[0]
        elif origin is Sequence:
            return types.GenericAlias(list, (args[0],)) | types.GenericAlias(tuple, (args[0], ...))
        elif origin is Mapping:
            return types.GenericAlias(dict, args)
        else:
            return type(None) if hint is None else hint


@cache
def field_hints(record: type) -> dict[str, Any]:
    hints = typing.get_type_hints(record, include_extras=True)
    return {f.name: hints[f.name] for f in dataclasses.fields(record)}


def conforms(value: Any, hint: Any) -> bool:
    hint = _resolved(hint)
    origin, args = typing.get_origin(hint), typing.get_args(hint)
    if origin is typing.Annotated:
        return conforms(value, args[0]) and all(_holds(value, bound) for bound in args[1:])
    if origin in (typing.Union, types.UnionType):
        return any(conforms(value, a) for a in args)
    if origin is Callable:
        return callable(value)
    if origin is not None:
        if type(value) is not origin:
            return False
        if origin is dict:
            return all(conforms(k, args[0]) and conforms(v, args[1]) for k, v in value.items())
        if origin is list or args[1:] == (...,):
            return all(conforms(x, args[0]) for x in value)
        return len(value) == len(args) and all(map(conforms, value, args))
    if dataclasses.is_dataclass(hint):
        return type(value) is hint and all(conforms(getattr(value, n), h) for n, h in field_hints(typing.cast(type, hint)).items())
    return type(value) is hint


def _holds(value: Any, bound: Any) -> bool:
    match bound:
        case annotated_types.Ge(ge=limit):
            return bool(value >= limit)
        case annotated_types.Gt(gt=limit):
            return bool(value > limit)
        case annotated_types.Le(le=limit):
            return bool(value <= limit)
        case annotated_types.Lt(lt=limit):
            return bool(value < limit)
        case annotated_types.MinLen(min_length=limit):
            return bool(len(value) >= limit)
        case annotated_types.MaxLen(max_length=limit):
            return bool(len(value) <= limit)
        case _:
            return True


class Values:
    """Values for the arguments of a program. Its constants are used too: its behaviour can change near them."""

    def __init__(self, numbers: Sequence[int] = (), texts: Sequence[str] = ()) -> None:
        near = (m + d for n in numbers for m in (n, -n) for d in (0, 1, -1))
        self.numbers = [n for n in dict.fromkeys(near) if abs(n) < 10_000]
        self.texts = [t for t in dict.fromkeys(texts) if 0 < len(t) < 50]

    # --- by size ------------------------------------------------------------------------------------------

    def of_size(self, hint: Any, size: int) -> Iterator[Any]:
        """Every value of a size. Values can share mutable parts with earlier ones, so copy them before use."""
        hint = _resolved(hint)
        origin, args = typing.get_origin(hint), typing.get_args(hint)
        if origin is typing.Annotated:
            yield from (v for v in self.of_size(args[0], size) if conforms(v, hint))
        elif origin in (typing.Union, types.UnionType):
            for member in args:
                yield from self.of_size(member, size)
        elif origin in (list, dict) or origin is tuple and args[1:] == (...,):
            item = types.GenericAlias(tuple, args) if origin is dict else args[0]
            for items in self._sequences(item, size):
                if origin is not dict:
                    yield origin(items)
                elif len(made := dict(items)) == len(items):
                    yield made
        elif origin is tuple:
            yield from self.together(args, size)
        elif dataclasses.is_dataclass(hint):
            if size > 0:                                        # a record costs one, so that recursive records end
                record = typing.cast(type, hint)
                yield from (record(*parts) for parts in self.together(list(field_hints(record).values()), size - 1))
        elif hint is type(None):
            yield from (None,) if size == 0 else ()
        elif hint is bool:
            yield from (False, True) if size == 0 else ()
        elif hint is int:
            yield from dict.fromkeys((size, -size))
            if size == 2:
                yield from (n for n in self.numbers if abs(n) > 6)
        elif hint is str:
            yield from map("".join, product(LETTERS, repeat=size))
            if size == 2:
                yield from self.texts
        else:
            raise NoValues(str(hint))

    def together(self, hints: Sequence[Any], size: int) -> Iterator[tuple[Any, ...]]:
        """Tuples whose components have this size in total."""
        if not hints:
            yield from ((),) if size == 0 else ()
        elif len(hints) == 1:
            yield from ((v,) for v in self.of_size(hints[0], size))
        else:
            for first in range(size + 1):
                for value in self.of_size(hints[0], first):
                    yield from ((value, *rest) for rest in self.together(hints[1:], size - first))

    def _sequences(self, item: Any, size: int) -> Iterator[tuple[Any, ...]]:
        if size == 0:
            yield ()
        for first in range(size):
            for value in self.of_size(item, first):
                yield from ((value, *rest) for rest in self._sequences(item, size - 1 - first))

    # --- at random ----------------------------------------------------------------------------------------

    def random(self, hint: Any, rng: random.Random, depth: int = 0) -> Any:
        hint = _resolved(hint)
        origin, args = typing.get_origin(hint), typing.get_args(hint)
        if origin is typing.Annotated:
            tries = [self.random(args[0], rng, depth) for _ in range(20)]
            return next((v for v in tries if conforms(v, hint)), tries[0])
        if origin in (typing.Union, types.UnionType):
            return self.random(min(args, key=_width) if depth > DEPTH else rng.choice(args), rng, depth + 1)
        if dataclasses.is_dataclass(hint):
            record = typing.cast(type, hint)
            return record(*(self.random(h, rng, depth + 1) for h in field_hints(record).values()))
        size = 0 if depth > DEPTH else rng.choice((0, 1, 1, 2, 2, 3, 4, 6))
        if origin is dict:
            return {self.random(args[0], rng, depth + 1): self.random(args[1], rng, depth + 1) for _ in range(size)}
        if origin is list or args[1:] == (...,):
            items = [self.random(args[0], rng, depth + 1) for _ in range(size)]
            if args[0] is int and rng.random() < 0.4:
                items.sort()
            return items if origin is list else tuple(items)
        if origin is tuple:
            return tuple(self.random(a, rng, depth + 1) for a in args)
        if hint is type(None):
            return None
        if hint is bool:
            return rng.random() < 0.5
        if hint is int:
            return rng.choice(self.numbers) if self.numbers and rng.random() < 0.15 else rng.randrange(-4, 8)
        if hint is str:
            if self.texts and rng.random() < 0.3:
                return rng.choice(self.texts)
            return "".join(rng.choice(MORE_LETTERS) for _ in range(size))
        raise NoValues(str(hint))


def _width(member: Any) -> int:
    """The number of fields: the narrowest member of a recursive union ends the recursion."""
    return len(field_hints(member)) if dataclasses.is_dataclass(member) and isinstance(member, type) else 0
