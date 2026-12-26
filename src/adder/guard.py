"""Calls of Adder functions from ordinary Python.

A proof holds for the arguments that a function accepts. The checker makes sure of them where Adder code calls it, and
nobody does where ordinary Python calls it. `guarded` checks them at run time:

    lower_bound = guarded(search.lower_bound)

Calls inside the Adder module are not affected and cost nothing.
"""
from __future__ import annotations

import functools
import inspect
import sys
import typing
from collections.abc import Callable, Iterator, Sequence
from dataclasses import fields, is_dataclass
from typing import Any

from adder import Mut, Own, clone
from adder.tool.replay.contract import Contract
from adder.tool.replay.instrument import define_ghosts, functions
from adder.tool.replay.values import broken, conforms
from adder.tool.source import SourceFile
from adder.tool.surface.blocks import parse


class BrokenContract(Exception):
    """The function does not accept these arguments. It has not been called."""


def guarded[**P, R](function: Callable[P, R], /) -> Callable[P, R]:
    """The function with a check of its arguments: exact types, refinements, `requires`, and no hidden sharing.

    What the function takes over as `Own` is copied, because the caller can still have it.
    """
    contract = _contract(function)
    signature = inspect.signature(function)
    modes = [typing.get_origin(h) for h in contract.hints]

    @functools.wraps(function)
    def call(*args: P.args, **kwargs: P.kwargs) -> R:
        bound = signature.bind(*args, **kwargs)
        bound.apply_defaults()
        values = [clone(bound.arguments[p]) if m is Own else bound.arguments[p] for p, m in zip(contract.params, modes, strict=True)]
        problem, cause = _problem(contract, values)
        if problem is not None:
            raise BrokenContract(f"{contract.brief(values)}: {problem}") from cause
        return typing.cast(R, contract.call(values))

    return call


def _contract(function: Callable[..., Any]) -> Contract:
    name = getattr(function, "__qualname__", repr(function))
    module = sys.modules.get(getattr(function, "__module__", ""))
    if module is None or not inspect.isfunction(function):
        raise TypeError(f"{name} is not a function of an Adder module")
    lines, _ = inspect.findsource(function)
    src = SourceFile(module.__file__ or module.__name__, "".join(lines))
    tree = parse(src)
    node = functions(tree).get(name)
    if src.edition is None or node is None:
        raise TypeError(f"{name} is not a function of an Adder module")
    namespace = dict(module.__dict__)
    define_ghosts(tree, src.path, namespace)
    return Contract(src, name, node, namespace)


def _problem(contract: Contract, values: Sequence[Any]) -> tuple[str | None, Exception | None]:
    for name, hint, value in zip(contract.params, contract.hints, values, strict=True):
        if not conforms(value, hint):
            kind, text = broken(value) or ("", "")
            return f"`{name}` breaks {text}" if kind == "class invariant" else f"`{name}` does not have the type that is declared for it", None
    if any(typing.get_origin(h) is Mut for h in contract.hints) and _shares(contract, values):
        return "something that the function changes is reachable in two ways", None
    for clause in contract.requires:
        try:
            holds = clause.holds(values, *values, None)
        except Exception as error:
            return f"requires {clause.text}, which cannot be evaluated", error
        if not holds:
            return f"requires {clause.text}", None
    return None, None


def _shares(contract: Contract, values: Sequence[Any]) -> bool:
    """Whether a part of a `Mut` argument also occurs elsewhere in the arguments.

    Read-only parts can be shared: nothing changes them, and `clone` does not preserve the sharing.
    """
    found = [[id(part) for part in _mutable_parts(v)] for v in values]
    changed = {part for i in contract.changed for part in found[i]}
    everything = [part for parts in found for part in parts if part in changed]
    return len(everything) > len(changed)


def _mutable_parts(value: Any) -> Iterator[Any]:
    cls = typing.cast(Any, type(value))
    parts: Any = ()
    if is_dataclass(cls):
        if getattr(cls, "__dataclass_params__").frozen:
            return
        parts = [getattr(value, f.name) for f in fields(cls)]
    elif cls in (list, dict, tuple):
        parts = value.values() if cls is dict else value
    elif cls is not set:
        return
    if cls is not tuple:
        yield value
    for part in parts:
        yield from _mutable_parts(part)
