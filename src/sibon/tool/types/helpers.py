"""Private methods that are only a part of the methods that call them.

A class invariant holds whenever something else can see an object. Nothing else sees what a private method without a contract
does to its own object, so its callers can also use it while an invariant is broken, or to break one for a while.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass

from sibon.tool.surface.blocks import contract_block
from sibon.tool.types.check import TypedModule, components
from sibon.tool.types.symbols import Function
from sibon.tool.types.ty import Fn, Record


def is_private(function: str) -> bool:
    name = function.rpartition(".")[2]
    return name.startswith("_") and not (name.startswith("__") and name.endswith("__"))


@dataclass(frozen=True, slots=True)
class Helper:
    """`callers`: the methods that call it on their own object. `whole`: whether nobody uses it in another way."""
    callers: frozenset[str]
    whole: bool


def helpers(typed: TypedModule) -> dict[str, Helper]:
    """The private methods without a contract that methods of their class call on their own object."""
    functions = typed.module.written
    component = components(typed.calls)
    callers: dict[str, set[str]] = {}
    for caller, called in typed.calls.items():
        for name in called:
            callers.setdefault(name, set()).add(caller)
    found: dict[str, Helper] = {}
    for name, fn in functions.items():
        if not _can_be_part(fn) or name in typed.calls.get(name, ()):
            continue
        uses = {c: _uses(functions.get(c), fn) for c in callers.get(name, ()) if component.get(c) != component.get(name)}
        own = frozenset(c for c, (calls, _) in uses.items() if calls)
        if own:
            found[name] = Helper(own, callers[name] <= own and not any(others for _, others in uses.values()))
    return found


def _is_method(fn: Function) -> bool:
    return bool(fn.params) and not fn.static and isinstance(fn.params[0].ty, Record) and fn.name.startswith(f"{fn.params[0].ty.name}.")


def _can_be_part(fn: Function) -> bool:
    return is_private(fn.name) and _is_method(fn) and not (
        fn.ghost or fn.invariant or fn.trusted or fn.attribute or fn.effect or fn.types or fn.origin or not fn.supported
        or any(isinstance(p.ty, Fn) for p in fn.params) or contract_block(fn.node) is not None)


def _uses(caller: Function | None, fn: Function) -> tuple[int, int]:
    """How often a method of the same class calls `fn` on its own object, and how often it mentions the name in another way."""
    if caller is None or not _is_method(caller) or caller.params[0].ty != fn.params[0].ty:
        return 0, 1
    this, name = caller.params[0].name, fn.name.rpartition(".")[2]
    called = {id(n.func) for n in ast.walk(caller.node) if isinstance(n, ast.Call)}
    own = [id(n) in called and isinstance(n.value, ast.Name) and n.value.id == this
           for n in ast.walk(caller.node) if isinstance(n, ast.Attribute) and n.attr == name]
    return own.count(True), own.count(False)
