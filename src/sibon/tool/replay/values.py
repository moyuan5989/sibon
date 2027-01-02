"""Python values of an annotation: whether a value conforms to it, all values of a size, and random values."""
from __future__ import annotations

import copy
import dataclasses
import enum
import itertools
import random
import types
import typing
from collections import defaultdict, deque
from collections.abc import Callable, Collection, Generator, Iterator, Mapping, Sequence
from contextlib import contextmanager
from functools import cache
from typing import TYPE_CHECKING, Any

import annotated_types

from sibon import Mut, Own, is_heap, same
from sibon.tool.surface.plain import NEW

if TYPE_CHECKING:
    from typing_extensions import TypeIs

LETTERS = "ab0"
MORE_LETTERS = "ab0 éß²İ"                       # `ß` and `İ` become longer in the other case; `²` is a digit to `isdigit` only
DEPTH = 6                                       # of random values
TRIES = 50                                      # to make a random object that satisfies its invariants
SMALL, KNOWN = 8, 100                           # the sizes that are searched for such objects, and how many are enough
PATIENCE = 50_000                               # how many small objects can break their invariants before there are no more of them
ATTEMPTS, ATTEMPTS_INSIDE = 60, 12              # values for a quantifier over a type, and for one inside another
ALL_ATTEMPTS = 1500                             # for one with all that are inside it
PARTS = 400                                     # of a random value, with the ones that were given up


class Undecided(BaseException):
    """Python cannot tell whether a specification holds: no counterexample to a `forall`, or no example for an `exists`, was found.
    No handler of the program can catch it."""


class NoValues(Exception):
    """There is no way to make values of this annotation."""


class _Forgetful(dict[int, Any]):
    """What `deepcopy` has copied already. It stays empty."""

    def __setitem__(self, key: int, value: Any) -> None:
        pass


def separate[T](value: T) -> T:
    """A copy whose parts are objects of their own, also if one object is several parts of the value, as in `[row, row]`."""
    return copy.deepcopy(value, _Forgetful())


class Table:
    """A function: the results for some arguments, and one for all others. It prints as a lambda."""

    def __init__(self, count: int, entries: Mapping[tuple[Any, ...], Any], default: Any) -> None:
        self.count = count
        self.entries = entries
        self.default = default

    def __call__(self, *args: Any) -> Any:
        assert len(args) == self.count
        return copy.deepcopy(self.entries.get(args, self.default) if self.entries else self.default)

    def __deepcopy__(self, _: object) -> Table:
        return self                                             # nothing can change it

    def shown(self, literal: Callable[[Any], str]) -> str:
        names = ", ".join("abcdefgh"[:self.count])
        head = f"lambda {names}:" if names else "lambda:"
        if not self.entries:
            return f"{head} {literal(self.default)}"
        single = self.count == 1
        table = ", ".join(f"{literal(k[0] if single else k)}: {literal(v)}" for k, v in self.entries.items())
        return f"{head} {{{table}}}.get({names if single else f'({names})'}, {literal(self.default)})"

    def __repr__(self) -> str:
        return self.shown(repr)


def _applied(value: Any, given: dict[Any, Any]) -> Any:
    """The value of a generic alias with arguments for its parameters."""
    if value in given:
        return given[value]
    params = getattr(value, "__parameters__", ())
    return value[tuple(given[p] for p in params)] if params else value


def resolved(hint: Any) -> Any:
    """Without aliases, `Mut`, `Own` and the read-only names of the containers."""
    while True:
        origin, args = typing.get_origin(hint), typing.get_args(hint)
        if isinstance(hint, typing.TypeAliasType):
            hint = hint.__value__
        elif isinstance(hint, typing.NewType):
            hint = hint.__supertype__
        elif origin in (Mut, Own):
            hint = args[0]
        elif isinstance(origin, typing.TypeAliasType):
            hint = _applied(origin.__value__, dict(zip(origin.__type_params__, args, strict=True)))
        elif origin is Sequence:
            return types.GenericAlias(list, (args[0],)) | types.GenericAlias(tuple, (args[0], ...))
        elif origin is Mapping:
            return types.GenericAlias(dict, args)
        else:
            return type(None) if hint is None else hint


def _factory(hint: Any) -> Any:
    """What makes the default of a `defaultdict` with such values."""
    kind: Any = resolved(hint)
    origin: Any = typing.get_origin(kind)
    return origin or kind


def item(container: Any, key: Any) -> Any:
    """`container[key]` in a specification, where a missing key of a `defaultdict` is an error."""
    if type(container) is defaultdict and key not in container:
        raise KeyError(key)
    return typing.cast(Any, container[key])


def heap_ordered(items: Any) -> bool:
    """`is_heap(items)`."""
    return all(not items[i] < items[(i - 1) // 2] for i in range(1, len(items)))


def meaning(value: object) -> object:
    """What a function of `sibon` that only specifications use does. Anything else is itself."""
    return alike if value is same else heap_ordered if value is is_heap else value


def alike(one: Any, other: Any) -> bool:
    """`same(one, other)`: equal, with the keys of all dictionaries in the same order."""
    kinds: tuple[Any, Any] = one.__class__, other.__class__
    if all(issubclass(k, dict) for k in kinds):
        return list(one) == list(other) and all(alike(one[k], other[k]) for k in one)
    if kinds[0] is kinds[1] and kinds[0] in (list, deque, tuple):
        return len(one) == len(other) and all(map(alike, one, other))
    if kinds[0] is kinds[1] and is_record(kinds[0]):
        return all(alike(getattr(one, n), getattr(other, n)) for n in field_hints(kinds[0]))
    return bool(one == other)


def data_class(cls: Any) -> Any:
    """A class with an `__init__` of its own, for the runs of the checker. `%new` makes an object from the values of its fields.

    Programs do not compare such objects, but the checker does.
    """
    made: Any = typing.cast(Any, dataclasses.dataclass(init=False))(cls)
    names = [f.name for f in dataclasses.fields(made)]

    def new(*parts: Any) -> Any:
        value: Any = object.__new__(made)
        for name, part in zip(names, parts, strict=True):
            setattr(value, name, part)
        value.__post_init__()
        return value

    setattr(made, NEW, staticmethod(new))
    return made


def maker(record: Any) -> Callable[..., Any]:
    """What makes an object of a class from the values of its fields."""
    from sibon.tool.replay.origin import fields_of
    names = [*(fields_of(record) or ())]
    if hasattr(record, NEW) or not names:
        return typing.cast(Callable[..., Any], getattr(record, NEW, record))

    def make(*values: Any) -> Any:                              # ordinary Python has an `__init__` with parameters of its own
        made = object.__new__(record)
        for name, value in zip(names, values, strict=True):
            setattr(made, name, value)
        return made
    return make


@cache
def is_record(cls: Any) -> bool:
    """Whether a class is a data class, or a class of a Sibon module with an `__init__` of its own."""
    from sibon.tool.replay.origin import fields_of
    return isinstance(cls, type) and (hasattr(cls, "__dataclass_fields__") or fields_of(typing.cast(Any, cls)) is not None)


@cache
def field_hints(record: type) -> dict[str, Any]:
    from sibon.tool.replay.origin import fields_of
    if (found := fields_of(record)) is not None:
        return found
    hints = typing.get_type_hints(record, include_extras=True)
    return {f.name: hints[f.name] for f in dataclasses.fields(record)}


@cache
def record_of(hint: Any) -> tuple[type, dict[str, Any]] | None:
    """The dataclass that an annotation such as `Pair` or `Pair[int, str]` names, and the annotations of its fields."""
    cls: Any = typing.get_origin(hint) or hint
    if not is_record(cls):
        return None
    given = dict(zip(cls.__type_params__, typing.get_args(hint)))
    return cls, {n: with_arguments(h, given) for n, h in field_hints(cls).items()}


def difference(old: Any, new: Any) -> tuple[str, Any, Any] | None:
    """The first field of an object with another value, or the whole value if it has no fields. A dictionary has an order too."""
    if type(old) is type(new) and (names := _fields(old)):
        return next(((f".{n}", getattr(old, n), getattr(new, n)) for n in names if not _same(getattr(old, n), getattr(new, n))), None)
    return None if _same(old, new) else ("", old, new)


def _same(old: Any, new: Any) -> bool:
    if type(old) is not type(new):
        return False
    if names := _fields(old):
        return all(_same(getattr(old, n), getattr(new, n)) for n in names)
    if isinstance(old, dict):
        return _same([*typing.cast(Any, old).items()], [*new.items()])
    if type(old) in (list, deque, tuple):
        return len(old) == len(new) and all(_same(a, b) for a, b in zip(old, new, strict=True))
    return bool(old == new)


def _fields(value: Any) -> list[str]:
    cls = typing.cast(Any, type(value))
    return [*field_hints(cls)] if is_record(cls) else []


def with_arguments(hint: Any, given: Mapping[Any, Any]) -> Any:
    """An annotation with other types in the place of type parameters."""
    if isinstance(hint, typing.TypeVar):
        return given.get(hint, hint)
    variables = getattr(hint, "__parameters__", ())
    return hint[tuple(given.get(v, v) for v in variables)] if variables and given else hint


@cache
def invariants(record: type) -> list[Callable[[Any], bool]]:
    """The `@invariant` methods of a class, also the ones of its bases."""
    from sibon.tool.replay.origin import runnable
    methods = {name: m for cls in reversed(record.__mro__) for name, m in vars(cls).items()}
    return [runnable(m) for m in methods.values() if getattr(m, "__sibon_invariant__", False)]


def _heirs(record: type) -> list[type]:
    """The classes that are allowed in the place of this one. The proofs do not know a class of another module."""
    heirs: list[type] = record.__subclasses__()
    return [c for c in heirs if c.__module__ == record.__module__]


NAMES = "a", "b", "c", "d", "e", ""                # few, so that they often mean the same thing


@dataclasses.dataclass(frozen=True, slots=True)
class Before:
    """In `Annotated[C, Before(name)]`: an object of which only the invariants above this one have to hold. Without a name, none has to."""
    invariant: str

    def of(self, record: type) -> list[Callable[[Any], bool]]:
        found = invariants(record)
        return found[:next((i for i, m in enumerate(found) if m.__name__ == self.invariant), 0)]




def _satisfied(invariant: Callable[[Any], bool], value: Any) -> bool:
    try:
        return bool(invariant(value))
    except (MemoryError, OverflowError, RecursionError):
        raise
    except Exception:                           # that is an error of the invariant, which has obligations of its own
        return False


def broken(value: Any, whole: bool = True) -> tuple[str, str] | None:
    """The first annotation of a field or class invariant that is false somewhere in a value, as an obligation.

    `whole`: also the invariants of the value itself.
    """
    record = typing.cast(Any, type(value))
    if is_record(record):
        for name, hint in field_hints(record).items():
            part = getattr(value, name, None)
            found = broken(part) or (("refinement", f"{name}:") if not conforms(part, hint) else None)
            if found is not None:
                return found
        return next((("class invariant", i.__qualname__) for i in invariants(record) if whole and not _satisfied(i, value)), None)
    parts: Any = value
    items = [*parts.keys(), *parts.values()] if type(value) in (dict, defaultdict) else parts if type(value) in (list, deque, tuple, set, frozenset) else ()
    return next((found for found in map(broken, items) if found is not None), None)


def _exactly(value: Any, cls: Any) -> bool:
    return type(value) is cls


def conforms(value: Any, hint: Any) -> bool:
    return checker(hint)(value)


@cache
def checker(hint: Any) -> Callable[[Any], bool]:
    """The test whether a value conforms to an annotation. Types are exact: `True` is not an `int`."""
    hint = resolved(hint)
    origin: Any = typing.get_origin(hint)
    args: tuple[Any, ...] = typing.get_args(hint)
    if origin is typing.Annotated:
        if isinstance(args[1], Before):
            fields, above = _fields_conform(args[0]), args[1].of(_record(args[0])[0])
            return lambda v: fields(v) and all(_satisfied(i, v) for i in above)
        base, bounds = checker(args[0]), args[1:]
        return lambda v: base(v) and all(_holds(v, bound) for bound in bounds)
    if origin is typing.Literal:
        return lambda v: any(_exactly(v, type(a)) and v == a for a in args)
    if origin in (typing.Union, types.UnionType):
        members = [*map(checker, args)]
        return lambda v: any(test(v) for test in members)
    if origin is Callable:
        return callable
    if origin is defaultdict:
        entries, made = checker(types.GenericAlias(dict, args)), _factory(args[1])
        return lambda v: _exactly(v, origin) and v.default_factory is made and entries(dict(v))
    if origin is dict:
        keys, items = map(checker, args)
        return lambda v: _exactly(v, origin) and all(map(keys, v)) and all(map(items, v.values()))
    if origin in (list, deque, set, frozenset) or origin is tuple and args[1:] == (...,):
        if args[0] in (int, bool, str):                         # much faster than a call for every element
            return lambda v: _exactly(v, origin) and {*map(type, v)} <= {args[0]}
        item = checker(args[0])
        return lambda v: _exactly(v, origin) and all(map(item, v))
    if origin is tuple:
        parts = [*map(checker, args)]
        return lambda v: _exactly(v, origin) and len(v) == len(parts) and all(test(x) for test, x in zip(parts, v, strict=True))
    if (found := record_of(hint)) is not None:
        fields, own = _fields_conform(hint), invariants(found[0])
        heirs = [checker(c) for c in _heirs(found[0])]
        return lambda v: fields(v) and all(_satisfied(i, v) for i in own) or any(test(v) for test in heirs)
    if isinstance(hint, typing.TypeVar):
        return _is_value
    if is_capability(hint):
        return lambda v: all(callable(getattr(v, name, None)) for name in methods_of(hint))
    return lambda v: _exactly(v, hint)


def type_arguments(hint: Any, value: Any) -> Iterator[tuple[typing.TypeVar, Any]]:
    """The parts of a value that stand for type parameters, with their parameters."""
    hint = resolved(hint)
    origin: Any = typing.get_origin(hint)
    args: tuple[Any, ...] = typing.get_args(hint)
    if isinstance(hint, typing.TypeVar):
        yield hint, value
    elif origin is typing.Annotated:
        yield from type_arguments(args[0], value)
    elif origin in (typing.Union, types.UnionType):
        for member in args:
            if conforms(value, member):
                yield from type_arguments(member, value)
    elif origin in (dict, defaultdict):
        for key, item in value.items():
            yield from type_arguments(args[0], key)
            yield from type_arguments(args[1], item)
    elif origin in (list, deque, set, frozenset, tuple):
        fixed = origin is tuple and args[1:] != (...,)
        for part, item in zip(args if fixed else itertools.repeat(args[0]), value):
            yield from type_arguments(part, item)
    elif (found := record_of(hint)) is not None and args:
        for name, part in found[1].items():
            yield from type_arguments(part, getattr(value, name))


def confusable(values: Collection[Any]) -> bool:
    """Whether a bool and an int occur at the same place of some values: they can be equal, but have no common type."""
    if {bool, int} <= {*map(type, values)}:
        return True
    tuples: list[tuple[Any, ...]] = [v for v in values if type(v) is tuple]
    columns = ([t[i] for t in tuples if i < len(t)] for i in range(max(map(len, tuples), default=0)))
    sets: list[frozenset[Any]] = [v for v in values if type(v) is frozenset]
    records: dict[Any, list[Any]] = {}
    for value in values:
        records.setdefault(typing.cast(Any, type(value)), []).append(value)
    fields = ([getattr(v, n) for v in same] for cls, same in records.items() for n in getattr(cls, "__dataclass_fields__", ()))
    return any(map(confusable, columns)) or any(sets) and confusable([x for s in sets for x in s]) or any(map(confusable, fields))


def _is_value(value: Any) -> bool:
    """Whether a value has one of the types that a type parameter stands for."""
    cls = typing.cast(Any, type(value))
    if cls in (tuple, frozenset):
        return all(map(_is_value, value))
    if dataclasses.is_dataclass(cls):
        return bool(getattr(cls, "__dataclass_params__").frozen) and conforms(value, cls)
    return cls in (int, bool, str) or isinstance(value, enum.Enum) and not isinstance(value, (int, str))


def _fields_conform(record: Any) -> Callable[[Any], bool]:
    """The class can be recursive, so the tests of its fields are looked up later."""
    found = record_of(record)
    assert found is not None
    cls, hints = found
    return lambda v: _exactly(v, cls) and all(hasattr(v, n) and conforms(getattr(v, n), h) for n, h in hints.items())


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


def is_capability(hint: Any) -> TypeIs[type]:
    """Whether an annotation names a `Capability` class."""
    return isinstance(hint, type) and bool(getattr(hint, "_is_protocol", False))


def capability_of(hint: Any) -> type | None:
    """The `Capability` class of a parameter, also under `Mut`."""
    found = resolved(hint)
    return found if is_capability(found) else None


def methods_of(capability: type) -> list[str]:
    members: Mapping[str, object] = vars(capability)
    return [n for n, v in members.items() if isinstance(v, types.FunctionType) and not n.startswith("__")]


@cache
def _stand_in(capability: type) -> type:
    """A class for a capability whose methods are the ones of the declaration. All its objects are alike."""
    def equal(one: object, other: object) -> bool:
        return type(one) is type(other)

    def number(_: object) -> int:
        return 0

    def shown(_: object) -> str:
        return f"{capability.__name__}()"

    return type(capability.__name__, (capability,), {"__eq__": equal, "__hash__": number, "__repr__": shown})


def _record(hint: Any) -> tuple[type, dict[str, Any]]:
    found = record_of(hint)
    assert found is not None
    return found


class Quantifiers:
    """`forall` and `exists` for Python, which tries some values. The answer is certain, or there is none."""

    def __init__(self, values: Values) -> None:
        self.values = values
        self.depth = self.tried = 0

    def __call__(self, universal: bool, hint: Any, claim: Callable[[Any], bool]) -> bool:
        few = ATTEMPTS if self.depth == 0 else ATTEMPTS_INSIDE
        if self.depth == 0:
            self.tried = 0
        self.depth += 1
        try:
            for value in itertools.islice(self._some(hint), few):
                self.tried += 1
                if self.tried > ALL_ATTEMPTS:
                    break
                if not conforms(value, hint):                   # chance does not always find an object that satisfies its conditions
                    continue
                try:
                    if bool(claim(value)) != universal:
                        return not universal
                except Undecided:
                    pass
        except NoValues:
            pass
        finally:
            self.depth -= 1
        raise Undecided

    def _some(self, hint: Any) -> Iterator[Any]:
        """Small values and random ones in turn."""
        rng = random.Random(str(hint))
        small = (v for size in range(SMALL) for v in self.values.of_size(hint, size))
        for value in small:
            yield value
            yield self.values.random(hint, rng)


class Values:
    """Values for the arguments of a program. Its constants are used too: its behaviour can change near them."""

    def __init__(self, numbers: Sequence[int] = (), texts: Sequence[str] = ()) -> None:
        near = (m + d for n in numbers for m in (n, -n) for d in (0, 1, -1))
        self.numbers = [n for n in dict.fromkeys(near) if abs(n) < 10_000]
        self.texts = [t for t in dict.fromkeys(texts) if 0 < len(t) < 50]
        self.letters = sorted({*MORE_LETTERS, *"".join(self.texts)})
        self.parts = 0
        self.present: Mapping[type, Sequence[Any]] | None = None        # what other arguments contain, for values that have to fit them
        self._known: dict[Any, tuple[Any, ...]] = {}
        self._left: int | None = None                           # of the patience

    @contextmanager
    def patient(self) -> Generator[None]:
        """Almost no object can satisfy invariants that relate fields: then the small ones end early, not after minutes."""
        before, self._left = self._left, PATIENCE
        try:
            yield
        finally:
            self._left = before

    # --- by size ------------------------------------------------------------------------------------------

    def of_size(self, hint: Any, size: int) -> Iterator[Any]:
        """Every value of a size. Values can share mutable parts with earlier ones, so copy them before use."""
        hint = resolved(hint) if not isinstance(hint, typing.TypeVar) else int
        origin, args = typing.get_origin(hint), typing.get_args(hint)
        if origin is typing.Annotated and isinstance(args[1], Before):
            yield from self._objects(args[0], size, args[1].of(_record(args[0])[0]))
        elif origin is typing.Annotated:
            yield from (v for v in self.of_size(args[0], size) if conforms(v, hint))
        elif origin is typing.Literal:
            yield from args if size == 0 else ()
        elif origin in (typing.Union, types.UnionType):
            for member in args:
                yield from self.of_size(member, size)
        elif origin is Callable:
            yield from self._functions(args[0], args[1], size)
        elif origin in (set, frozenset):
            costs = [(cost + 1, v) for cost in range(size) for v in self.of_size(args[0], cost)]
            yield from map(origin, _choices(costs, size))
        elif origin is defaultdict:
            yield from (defaultdict(_factory(args[1]), v) for v in self.of_size(types.GenericAlias(dict, args), size))
        elif origin in (list, deque, dict) or origin is tuple and args[1:] == (...,):
            item = types.GenericAlias(tuple, args) if origin is dict else args[0]
            for items in self._sequences(item, size):
                if origin is not dict:
                    yield origin(items)
                elif len(made := dict(items)) == len(items):
                    yield made
        elif origin is tuple:
            yield from self.together(args, size)
        elif record_of(hint) is not None:
            yield from self._objects(hint, size, invariants(_record(hint)[0]))
        elif isinstance(hint, enum.EnumType):
            yield from hint if size == 0 else ()
        elif is_capability(hint):
            yield from (_stand_in(hint)(),) if size == 0 else ()
        elif hint is type(None):
            yield from (None,) if size == 0 else ()
        elif hint is bool:
            yield from (False, True) if size == 0 else ()
        elif hint is int:
            yield from dict.fromkeys((size, -size))
            if size == 2:
                yield from (n for n in self.numbers if abs(n) > 6)
        elif hint is str:
            yield from map("".join, itertools.product(LETTERS, repeat=size))
            if size == 2:
                yield from self.texts
        else:
            raise NoValues(str(hint))

    def _objects(self, hint: Any, size: int, own: Sequence[Callable[[Any], bool]]) -> Iterator[Any]:
        if size > 0:                                            # a record costs one, so that recursive records end
            record, hints = _record(hint)
            objects = (maker(record)(*parts) for parts in self.together(list(hints.values()), size - 1))
            yield from self._valid(objects, own) if own else objects

    def _valid(self, objects: Iterator[Any], own: Sequence[Callable[[Any], bool]]) -> Iterator[Any]:
        while self._left != 0 and (value := next(objects, None)) is not None:
            if all(_satisfied(i, value) for i in own):
                yield value
            elif self._left is not None:
                self._left -= 1

    def _smallest(self, hint: Any) -> tuple[Any, ...]:
        """Some objects that satisfy their invariants, for when chance does not find any."""
        if hint in self._known:
            return self._known[hint]
        with self.patient():
            self._known[hint] = tuple(itertools.islice((v for size in range(SMALL) for v in self.of_size(hint, size)), KNOWN))
        return self._known[hint]

    def _functions(self, params: Sequence[Any], result: Any, size: int) -> Iterator[Table]:
        """Constant functions, and functions that differ from one for one list of arguments."""
        yield from (Table(len(params), {}, default) for default in self.of_size(result, size))
        if params and size > 0:
            for args, value, default in self.together([types.GenericAlias(tuple, tuple(params)), result, result], size - 1):
                if value != default and _hashable(args):
                    yield Table(len(params), {args: value}, default)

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

    def _changed(self, text: str, rng: random.Random) -> str:
        """A text that is close to a known one: few random texts mean anything to a parser."""
        for _ in range(rng.choice((1, 1, 2, 3))):
            at, removed = rng.randrange(len(text) + 1), rng.randrange(2)
            text = text[:at] + rng.choice(("", *self.letters)) + text[at + removed:]
        return text

    def kind(self, value: object) -> object:
        """A value without what seldom decides how a program goes on: numbers but for their sign, unknown texts, repetition."""
        parts: Any = value
        if type(value) is int:
            return (value > 0) - (value < 0)
        if isinstance(value, str):
            return value if value in self.texts else value != ""
        if isinstance(value, dict):
            return frozenset((self.kind(k), self.kind(v)) for k, v in parts.items())
        if isinstance(value, tuple):
            return tuple(self.kind(v) for v in parts)
        if isinstance(value, (list, deque, set, frozenset)):
            return frozenset(self.kind(v) for v in parts)
        if dataclasses.is_dataclass(value):
            return type(parts).__name__, *(self.kind(getattr(parts, f.name)) for f in dataclasses.fields(value))
        return parts if _hashable(parts) else None

    def near(self, hint: Any, value: Any, rng: random.Random) -> Any:
        """A value that differs from another one in one place. It can share parts with it."""
        hint = resolved(hint)
        origin, args = typing.get_origin(hint), typing.get_args(hint)
        if origin is typing.Annotated and not isinstance(args[1], Before):
            return next((v for v in (self.near(args[0], value, rng) for _ in range(20)) if conforms(v, hint)), value)
        if origin in (typing.Union, types.UnionType):
            return self.near(next((a for a in args if conforms(value, a)), rng.choice(args)), value, rng) if rng.random() < 0.7 else self.random(hint, rng)
        if origin in (list, deque) or args[1:] == (...,):
            items = self._near_items(args[0], [*value], rng)
            return items if origin is list else typing.cast(Any, origin(items))
        if origin is tuple and args:
            at = rng.randrange(len(args))
            return *value[:at], self.near(args[at], value[at], rng), *value[at + 1:]
        if origin is dict:
            entries: dict[Any, Any] = {**value}
            if not entries or rng.random() < 0.3:
                return entries | {self.random(args[0], rng, 1): self.random(args[1], rng, 1)}
            key = rng.choice([*entries])
            if rng.random() < 0.3:
                del entries[key]
            else:
                entries[key] = self.near(args[1], entries[key], rng)
            return entries
        if type(value) is str and self.texts and rng.random() < 0.7:
            return rng.choice(self.texts)
        if type(value) is int and rng.random() < 0.5:
            return value + rng.choice((1, -1, 1, 2, 5))
        if (found := record_of(hint)) is not None and type(value) is found[0] and (fields := [*found[1].items()]):
            record: Any = found[0]
            own, given = invariants(record), [getattr(value, name) for name, _ in fields]
            for _ in range(TRIES):
                at = rng.randrange(len(fields))
                made = maker(record)(*given[:at], self.near(fields[at][1], given[at], rng), *given[at + 1:])
                if all(_satisfied(i, made) for i in own):
                    return made
            return value
        return self.random(hint, rng)

    def _near_items(self, hint: Any, items: list[Any], rng: random.Random) -> list[Any]:
        """Items with one more, one less, or one that is different."""
        at, way = rng.randrange(len(items) + 1), rng.randrange(6)
        if at < len(items) and way == 0:
            del items[at]
        elif at < len(items) and way == 1:
            items.insert(rng.randrange(len(items) + 1), items[at])
        elif at < len(items) and way in (2, 3):
            items[at] = self.near(hint, items[at], rng)
        elif items and way == 4:
            new = rng.choice(items)
            for _ in range(rng.choice((1, 2, 3))):
                new = self.near(hint, new, rng)
            items.append(new)
        else:
            items.append(self.random(hint, rng, 1))
        return items

    def random(self, hint: Any, rng: random.Random, depth: int = 0) -> Any:
        """Containers inside containers multiply, and so do the attempts to satisfy conditions. After `PARTS` parts, the
        rest of the value is as small as possible.
        """
        self.parts = 0 if depth == 0 else self.parts + 1
        enough = self.parts > PARTS
        hint = resolved(hint) if not isinstance(hint, typing.TypeVar) else int
        origin, args = typing.get_origin(hint), typing.get_args(hint)
        partly = origin is typing.Annotated and isinstance(args[1], Before)
        if origin is typing.Annotated and not partly:
            first = self.random(args[0], rng, depth + 1)
            tries = (self.random(args[0], rng, depth + 1) for _ in range(20))
            return first if conforms(first, hint) else next((v for v in tries if conforms(v, hint)), first)
        if origin is typing.Literal:
            return rng.choice(args)
        if origin in (typing.Union, types.UnionType):
            return self.random(min(args, key=_width) if depth > DEPTH or enough else rng.choice(args), rng, depth + 1)
        if partly or record_of(hint) is not None:
            record, hints = _record(args[0] if partly else hint)
            own = args[1].of(record) if partly else invariants(record)
            made: Any = maker(record)(*(self.random(h, rng, depth + 1) for h in hints.values()))
            for _ in range(TRIES):
                if all(_satisfied(i, made) for i in own):
                    return made
                if self.parts > PARTS:
                    break
                made = maker(record)(*(self.random(h, rng, depth + 1) for h in hints.values()))
            return copy.deepcopy(rng.choice(self._smallest(hint) or (made,)))     # two of them must not share anything
        size = 0 if depth > DEPTH or enough else rng.choice((0, 1, 1, 2, 2, 3, 4, 6))
        if origin is Callable:
            params, result = args
            given = [tuple(self.random(p, rng, depth + 1) for p in params) for _ in range(size if params else 0)]
            entries = {a: self.random(result, rng, depth + 1) for a in given if _hashable(a)}
            return Table(len(params), entries, self.random(result, rng, depth + 1))
        if origin is defaultdict:
            return defaultdict(_factory(args[1]), self.random(types.GenericAlias(dict, args), rng, depth))
        if origin is dict:
            return {self.random(args[0], rng, depth + 1): self.random(args[1], rng, depth + 1) for _ in range(size)}
        if origin in (set, frozenset):
            made = (self.random(args[0], rng, depth + 1) for _ in range(size))
            return {*made} if origin is set else frozenset(made)
        if origin in (list, deque) or args[1:] == (...,):
            items = [self.random(args[0], rng, depth + 1) for _ in range(size)]
            if args[0] is int and rng.random() < 0.4:
                items.sort()
            return items if origin is list else typing.cast(Any, origin(items))
        if origin is tuple:
            return tuple(self.random(a, rng, depth + 1) for a in args)
        if isinstance(hint, enum.EnumType):
            return rng.choice([*hint])
        if is_capability(hint):
            return _stand_in(hint)()
        if hint is type(None):
            return None
        if hint is bool:
            return rng.random() < 0.5
        if self.present is not None and hint in (int, str):
            some = self.present.get(hint)
            if some and rng.random() < (0.6 if hint is str else 0.2):
                return rng.choice(some)
            if hint is str:
                return rng.choice(self.texts) if self.texts and rng.random() < 0.2 else rng.choice(NAMES)
        if hint is int:
            return rng.choice(self.numbers) if self.numbers and rng.random() < 0.15 else rng.randrange(-4, 8)
        if hint is str:
            if self.texts and rng.random() < 0.3:
                return self._changed(rng.choice(self.texts), rng) if rng.random() < 0.5 else rng.choice(self.texts)
            return "".join(rng.choice(MORE_LETTERS) for _ in range(size))
        raise NoValues(str(hint))


def _hashable(value: Any) -> bool:
    try:
        hash(value)
    except TypeError:
        return False
    return True


def weight(value: Any) -> int:
    """What a value counts in a measure: see `vc/sizes.py`."""
    return value if type(value) is int else _size(value)


def _size(value: Any) -> int:
    parts: Any = value
    if isinstance(value, str):
        return len(value)
    if isinstance(value, (list, deque, tuple, set, frozenset)):
        return sum(1 + _size(v) for v in parts)
    if isinstance(value, dict):
        return sum(1 + _size(k) + _size(v) for k, v in parts.items())
    if dataclasses.is_dataclass(value):
        return sum(1 + _size(getattr(value, f.name)) for f in dataclasses.fields(value))
    return 0


def _choices(costs: Sequence[tuple[int, Any]], total: int) -> Iterator[tuple[Any, ...]]:
    """The selections of values, without repetition or regard to order, whose costs add up to `total`."""
    if total == 0:
        yield ()
    for i, (cost, value) in enumerate(costs):
        if cost <= total:
            yield from ((value, *rest) for rest in _choices(costs[i + 1:], total - cost))


def _width(member: Any) -> int:
    """The number of fields: the narrowest member of a recursive union ends the recursion."""
    found = record_of(member)
    return len(found[1]) if found is not None else 0
