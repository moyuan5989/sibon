"""Exhaustiveness of `match` (S420), after Maranget, "Warnings for pattern matching" (2007)."""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass

from adder.tool.types.ty import BOOL, NONE, Choice, Never, Record, TupleFix, Ty, Union, runtime_class

type Key = tuple[str, object]


@dataclass(frozen=True, slots=True)
class Wild:
    """Matches everything."""


@dataclass(frozen=True, slots=True)
class Built:
    """Matches values built by one constructor whose parts match."""
    key: Key
    parts: tuple[Pattern, ...]


@dataclass(frozen=True, slots=True)
class Either:
    options: tuple[Pattern, ...]


type Pattern = Wild | Built | Either
type Fields = Callable[[str], tuple[Ty, ...]]

WILD = Wild()


def member_key(ty: Ty) -> Key:
    """The constructor that injects a member into a union."""
    return ("is", runtime_class(ty))


def option_key(ty: Choice, option: str) -> Key:
    return "option", f"{ty.name}.{option}"


def _constructors(ty: Ty, fields: Fields) -> list[tuple[Key, tuple[Ty, ...]]] | None:
    """The constructors of a type and their parts, or None if there are infinitely many."""
    match ty:
        case Union(members):
            return [(member_key(m), (m,)) for m in members]
        case Record(name):
            return [(("record", name), fields(name))]
        case Choice():
            return [(option_key(ty, option), ()) for option in ty.options]
        case TupleFix(items):
            return [(("tuple", len(items)), items)]
        case Never():
            return []
        case _:
            if ty == BOOL:
                return [(("literal", True), ()), (("literal", False), ())]
            return [(("literal", None), ())] if ty == NONE else None


def _tests(pattern: Pattern) -> bool:
    return isinstance(pattern, Built) or (isinstance(pattern, Either) and any(_tests(o) for o in pattern.options))


def _specialise(rows: Sequence[tuple[Pattern, ...]], key: Key, arity: int) -> list[tuple[Pattern, ...]]:
    """The rows that match a value built by `key`, with its parts in front."""
    out: list[tuple[Pattern, ...]] = []
    for first, *rest in rows:
        match first:
            case Wild():
                out.append((*(WILD,) * arity, *rest))
            case Built(k, parts):
                if k == key:
                    out.append((*parts, *rest))
            case Either(options):
                out.extend(_specialise([(o, *rest) for o in options], key, arity))
    return out


def _default(rows: Sequence[tuple[Pattern, ...]]) -> list[tuple[Pattern, ...]]:
    """The rows that match a value whose constructor no row mentions."""
    out: list[tuple[Pattern, ...]] = []
    for first, *rest in rows:
        if isinstance(first, Wild):
            out.append(tuple(rest))
        elif isinstance(first, Either):
            out.extend(_default([(o, *rest) for o in first.options]))
    return out


def missing(rows: Sequence[tuple[Pattern, ...]], types: Sequence[Ty], fields: Fields) -> list[str] | None:
    """A sequence of values that no row matches, as text, or None if the rows are exhaustive."""
    if not types:
        return None if rows else []
    first, *rest = types
    # A record can contain itself, so take one apart only for a row that looks inside.
    whole = (isinstance(first, Record) or (isinstance(first, Union) and len(rows) > 0)) \
        and not any(_tests(row[0]) for row in rows)
    constructors = None if whole else _constructors(first, fields)
    if constructors is None:
        tail = missing(_default(rows), rest, fields)
        return None if tail is None else ["_", *tail]
    for key, parts in constructors:
        found = missing(_specialise(rows, key, len(parts)), [*parts, *rest], fields)
        if found is not None:
            return [_describe(key, found[:len(parts)]), *found[len(parts):]]
    return None


def _describe(key: Key, parts: Sequence[str]) -> str:
    kind, value = key
    if kind == "is":
        text = parts[0]
        return f"{value}()" if text == "_" else text
    if kind == "record":
        value = str(value).partition("[")[0]
        return f"{value}({', '.join(parts) if any(p != '_' for p in parts) else ''})"
    if kind == "tuple":
        return f"({', '.join(parts)}{',' if len(parts) == 1 else ''})"
    return str(value) if kind == "option" else repr(value)
