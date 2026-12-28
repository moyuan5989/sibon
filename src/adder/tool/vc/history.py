"""What `calls(c.m)` stands for: the calls of a method of a capability since the function started, in their order.

A history is a variable of the state that only grows. It has a record for every call, also for one that raised.
"""
from __future__ import annotations

import ast
import dataclasses
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from typing import cast

from adder.tool.bir import ir
from adder.tool.types.symbols import Function, Module, record_of_calls
from adder.tool.types.ty import Cap, TupleOf


@dataclass(frozen=True, slots=True)
class History:
    """The calls of `method` through the parameter `owner`."""
    owner: str
    method: Function

    @property
    def name(self) -> str:
        return ir.history(self.owner, self.method.node.name)

    @property
    def ty(self) -> TupleOf:
        return TupleOf(record_of_calls(self.method))


def histories(fn: Function, module: Module) -> Mapping[str, History]:
    """The ones that the specifications of a function mention."""
    capabilities = {p.name: p.ty for p in fn.params if isinstance(p.ty, Cap)}
    found: dict[str, History] = {}
    for node in ast.walk(fn.node) if capabilities else ():
        match node:
            case ast.Call(func=ast.Name(id=name), args=[ast.Attribute(value=ast.Name(id=owner), attr=method)]) \
                    if module.vocabulary.get(name) == "calls" and owner in capabilities:
                made = History(owner, module.capabilities[capabilities[owner].name].methods[method])
                found[made.name] = made
            case _:
                pass
    return found


def _parts(node: object) -> Iterator[object]:
    yield node
    if isinstance(node, tuple):
        for part in cast(tuple[object, ...], node):
            yield from _parts(part)
    elif dataclasses.is_dataclass(node):
        for field in dataclasses.fields(node):
            yield from _parts(getattr(node, field.name))


def handed_on(node: object) -> set[str]:
    """The variables that are arguments of calls in a part of a function."""
    calls = (c for c in _parts(node) if isinstance(c, (ir.Call, ir.Each)))
    return {a.place.root for c in calls for a in c.args if isinstance(a, ir.Use)}


def mentions(formula: ir.Formula) -> bool:
    return any(isinstance(p, ir.Place) and ir.is_history(p.root) for p in _parts((formula.before, formula.arg)))
