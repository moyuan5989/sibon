"""Class invariants that the source does not have.

Only the methods of a class with an `__init__` of its own make its objects, so many facts hold for all of them although nobody wrote
them down: the room of every meeting is one of the rooms. The checker guesses such facts from the types of the fields, drops the
ones that are false for some object that calls make, and then the ones that some function could break, until it can prove the rest.
"""
from __future__ import annotations

import ast
from collections.abc import Collection, Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import islice

from sibon.tool.source import Found, SourceFile
from sibon.tool.types.symbols import Module, RecordInfo
from sibon.tool.types.table import HEAP_FUNCTIONS, heap_method
from sibon.tool.types.ty import INT, NONE, STR, Choice, DictOf, ListOf, New, Record, SetOf, TupleFix, TupleOf, Ty, Union

DEEPEST = 2                                     # collections inside each other
MOST = 2_000                                      # guesses for one class


@dataclass(frozen=True, slots=True)
class _Part:
    """A value inside an object: `text` with the variables that the `for` clauses bind."""
    text: str
    ty: Ty
    loops: tuple[str, ...] = ()
    within: str = ""                            # the field that it is a key or an element of

    def holds(self, claim: str) -> str:
        return f"all({claim} {' '.join(self.loops)})" if self.loops else claim


def _inside(part: _Part, records: dict[str, RecordInfo]) -> Iterator[_Part]:
    yield part
    name = f"x{len(part.loops)}"
    deeper = len(part.loops) < DEEPEST
    match part.ty:
        case Record(name=record) if part.text != "self" and record in records:
            for f in records[record].fields:
                yield from _inside(replace(part, text=f"{part.text}.{f.name}", ty=f.ty, within=""), records)
        case TupleFix(items=items):
            for i, ty in enumerate(items):
                yield from _inside(replace(part, text=f"{part.text}[{i}]", ty=ty, within=""), records)
        case DictOf(key=key, value=value) if deeper:
            yield from _inside(_Part(name, key, (*part.loops, f"for {name} in {part.text}"), part.text), records)
            yield from _inside(_Part(name, value, (*part.loops, f"for {name} in {part.text}.values()")), records)
        case ListOf(elem=elem) | SetOf(elem=elem) | TupleOf(elem=elem) if deeper:
            yield from _inside(_Part(name, elem, (*part.loops, f"for {name} in {part.text}"), part.text), records)
        case _:
            pass


def _guesses(info: RecordInfo, records: dict[str, RecordInfo], heaps: Collection[str]) -> Iterator[str]:
    fields = [_Part(f"self.{f.name}", f.ty) for f in info.fields]
    yield from (f"is_heap({f.text})" for f in fields if f.text in heaps)
    known = [(f.text, f.ty.key if isinstance(f.ty, DictOf) else f.ty.elem) for f in fields if isinstance(f.ty, (DictOf, SetOf, ListOf))]
    numbers = [f.text for f in fields if f.ty == INT]
    for part in (p for f in fields for p in _inside(f, records)):
        ty, given = part.ty, ""
        if isinstance(ty, Union) and NONE in ty.members and len(ty.members) == 2:
            ty, given = next(m for m in ty.members if m != NONE), f"{part.text} is None or "
        if ty in (INT, STR) or isinstance(ty, (New, Choice, TupleFix)):
            yield from (part.holds(f"{given}{part.text} in {text}") for text, elem in known if elem == ty and text != part.within)
        if ty == INT:
            yield from (part.holds(f"{given}{part.text} {test}") for test in ("> 0", ">= 0"))
            yield from (part.holds(f"{given}{part.text} {test} {n}") for n in numbers if n != part.text for test in ("<", "<="))
    for field, ty in ((f.text, f.ty) for f in fields):
        if isinstance(ty, DictOf) and isinstance(ty.value, Record) and ty.value.name in records:
            yield from (f"all(x0 == x1.{f.name} for x0, x1 in {field}.items())" for f in records[ty.value.name].fields if f.ty == ty.key)


def _heaps(info: RecordInfo) -> set[str]:
    """What the methods of a class pass to the functions of `heapq`, which the types have made methods of the list."""
    names = {*map(heap_method, HEAP_FUNCTIONS)}
    return {ast.unparse(n.value) for n in ast.walk(info.node) if isinstance(n, ast.Attribute) and n.attr in names}


def guesses(src: SourceFile, module: Module) -> list[Found]:
    """What may hold for the objects of the classes of a module. Trusted code, which can do anything, never gets or makes such objects."""
    return [Found(src.path, name, claim) for name, info in module.records.items()
            if info.plain and not info.params and not info.abstract and src.owns(info.node) for claim in islice(_guesses(info, module.records, _heaps(info)), MOST)]


def strongest(found: Sequence[Found]) -> tuple[Found, ...]:
    """Without `x >= 0` if there is `x > 0`."""
    known = {_weaker(f) for f in found}
    return tuple(f for f in dict.fromkeys(found) if f not in known)


def _weaker(fact: Found) -> Found | None:
    claim = fact.claim.replace(" > ", " >= ").replace(" < ", " <= ")
    return replace(fact, claim=claim) if claim != fact.claim else None


def weakened(found: Sequence[Found], broken: Collection[Found]) -> tuple[Found, ...]:
    """Without the broken ones, but with `x >= 0` for `x > 0`."""
    return strongest([f for each in found if (f := _weaker(each) if each in broken else each) is not None])
