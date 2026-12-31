"""Calls of Sibon functions from ordinary Python.

A proof holds for the arguments that a function accepts. The checker makes sure of them where Sibon code calls it, and
nobody does where ordinary Python calls it. `guarded` checks them at run time:

    lower_bound = guarded(search.lower_bound)

Calls inside the Sibon module are not affected and cost nothing. The proof also relies on what the contracts of capabilities
say, so the answers of the ones that are passed to a guarded function are checked too.
"""
from __future__ import annotations

import functools
import inspect
import typing
from collections import defaultdict, deque
from collections.abc import Callable, Iterator, Sequence
from dataclasses import is_dataclass
from typing import Any

from sibon import Mut, Own, clone
from sibon.errors import BrokenContract
from sibon.tool.replay.contract import Contract, shown
from sibon.tool.replay.origin import Runnable, origin
from sibon.tool.replay.values import Undecided, broken, capability_of, confusable, conforms, field_hints, is_record, methods_of, type_arguments


__all__ = ["BrokenContract", "guarded"]


def guarded[**P, R](function: Callable[P, R], /) -> Callable[P, R]:
    """The function with a check of its arguments: exact types, refinements, `requires`, and no hidden sharing.

    What the function takes over as `Own` is copied, because the caller can still have it. For an async function, all of
    this happens when it starts to run, because the caller can change the arguments between the call and `await`.
    """
    contract = _contract(function)
    signature = inspect.signature(function)
    modes = [typing.get_origin(h) for h in contract.hints]
    capabilities = {i: _checked(c) for i, h in enumerate(contract.hints) if (c := capability_of(h)) is not None}

    def checked(args: tuple[Any, ...], kwargs: dict[str, Any]) -> list[Any]:
        bound = signature.bind(*args, **kwargs)
        bound.apply_defaults()
        values = [clone(bound.arguments[p]) if m is Own else bound.arguments[p] for p, m in zip(contract.params, modes, strict=True)]
        problem, cause = _problem(contract, values)
        if problem is not None:
            raise BrokenContract(f"{contract.brief(values)}: {problem}") from cause
        for i, wrapper in capabilities.items():
            values[i] = wrapper(values[i])
        return values

    @functools.wraps(function)
    def call(*args: P.args, **kwargs: P.kwargs) -> R:
        return typing.cast(R, contract.call(checked(args, kwargs)))

    @functools.wraps(function)
    async def call_async(*args: P.args, **kwargs: P.kwargs) -> Any:
        return await contract.call(checked(args, kwargs))

    return typing.cast(Callable[P, R], call_async) if inspect.iscoroutinefunction(function) else call


def _checked(capability: type) -> Callable[[Any], Any]:
    """A class of wrappers for implementations of a capability. They let only answers through that its contract allows."""
    def method(name: str) -> Callable[..., Any]:
        declared = getattr(capability, name)
        contract, signature = _contract(declared), inspect.signature(declared)

        def bind(this: Any, args: tuple[Any, ...], keywords: dict[str, Any]) -> tuple[list[Any], inspect.BoundArguments]:
            """The arguments, with the defaults of the declaration. The ones of the implementation can be different."""
            bound = signature.bind(this, *args, **keywords)
            bound.apply_defaults()
            return [bound.arguments[p] for p in contract.params], bound

        def wrong(values: Sequence[Any], what: str) -> BrokenContract:
            return BrokenContract(f"{contract.brief(values)} {what}, which its contract does not allow")

        def unclear(values: Sequence[Any], what: str) -> BrokenContract:
            return BrokenContract(f"{contract.brief(values)} {what}, and no run can decide whether its contract allows that")

        def returned(values: Sequence[Any], result: Any) -> Any:
            try:
                missed = any(r.condition is not None and r.condition.holds(values, *values, None) for r in contract.raises)
                if missed or not conforms(result, contract.result) or not all(c.holds(values, *values, result) for c in contract.ensures):
                    raise wrong(values, f"returned {shown(result)}")
            except Undecided:
                raise unclear(values, f"returned {shown(result)}") from None
            return result

        def raised(values: Sequence[Any], error: Exception) -> None:
            try:
                declared = [r for r in contract.raises if isinstance(error, r.exception)
                            and _alike(type(error), r.exception)
                            and (r.condition is None or r.condition.holds(values, *values, None))]
                if broken(error) is not None or not declared or any(r.then and not r.then.holds(values, *values, error) for r in declared):
                    raise wrong(values, f"raised {shown(error)}") from error
            except Undecided:
                raise unclear(values, f"raised {shown(error)}") from error

        def call(this: Any, *args: Any, **keywords: Any) -> Any:
            values, bound = bind(this, args, keywords)
            try:
                result = getattr(this.__wrapped__, name)(*bound.args[1:], **bound.kwargs)
            except Exception as error:
                raised(values, error)
                raise
            return returned(values, result)

        async def call_async(this: Any, *args: Any, **keywords: Any) -> Any:
            values, bound = bind(this, args, keywords)
            try:
                result = await getattr(this.__wrapped__, name)(*bound.args[1:], **bound.kwargs)
            except Exception as error:
                raised(values, error)
                raise
            return returned(values, result)

        return call_async if inspect.iscoroutinefunction(declared) else call

    def start(this: Any, implementation: Any) -> None:
        this.__wrapped__ = implementation           # no method of a capability has such a name

    def text(this: Any) -> str:
        return repr(this.__wrapped__)

    members = {"__init__": start, "__repr__": text} | {n: method(n) for n in methods_of(capability)}
    return typing.cast(Callable[[Any], Any], type(capability.__name__, (), members))


def _contract(function: Callable[..., Any]) -> Contract:
    name = getattr(function, "__qualname__", repr(function))
    if inspect.ismethod(function):
        raise TypeError(f"guard the function of the class, and pass it the object: guarded({name})(...)")
    if name.endswith(".__init__"):
        raise TypeError(f"guard a function that makes the object: {name} has no object to check yet")
    found = origin(function)
    if found is None or name not in found.nodes:
        raise TypeError(f"{name} is not a function of a Sibon module")
    return Contract(found.src, name, found.nodes[name], found.namespace, Runnable)


def _alike(error: type[Exception], declared: type[Exception]) -> bool:
    """Whether the program treats an exception of a declared class and one of this subclass alike. With another base it could not."""
    above = error.__mro__
    return all(len(c.__bases__) == 1 for c in above[:above.index(declared)])


def _problem(contract: Contract, values: Sequence[Any]) -> tuple[str | None, Exception | None]:
    for name, hint, value in zip(contract.params, contract.hints, values, strict=True):
        if not conforms(value, hint):
            kind, text = broken(value) or ("", "")
            return f"`{name}` breaks {text}" if kind == "class invariant" else f"`{name}` does not have the type that is declared for it", None
    of_types: dict[typing.TypeVar, list[Any]] = {}
    for hint, value in zip(contract.hints, values, strict=True):
        for parameter, part in type_arguments(hint, value):
            of_types.setdefault(parameter, []).append(part)
    for parameter, parts in of_types.items():
        if confusable(parts):
            return f"`{parameter.__name__}` would stand for both bool and int", None
    if any(typing.get_origin(h) is Mut for h in contract.hints) and _shares(contract, values):
        return "something that the function changes is reachable in two ways", None
    for clause in contract.requires:
        try:
            holds = clause.holds(values, *values, None)
        except Undecided:
            return f"requires {clause.text}, which no run can decide", None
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
    changed |= {id(values[i]) for i in contract.changed if capability_of(contract.hints[i]) is not None}
    for parts, value, hint in zip(found, values, contract.hints, strict=True):
        if capability_of(hint) is not None and id(value) not in parts:
            parts.append(id(value))
    everything = [part for parts in found for part in parts if part in changed]
    return len(everything) > len(changed)


def _mutable_parts(value: Any) -> Iterator[Any]:
    cls = typing.cast(Any, type(value))
    parts: Any = ()
    if is_record(cls):
        if is_dataclass(cls) and getattr(cls, "__dataclass_params__").frozen:
            return
        parts = [getattr(value, name) for name in field_hints(cls)]
    elif cls in (list, deque, dict, defaultdict, tuple):
        parts = value.values() if cls in (dict, defaultdict) else value
    elif cls is not set:
        return
    if cls is not tuple:
        yield value
    for part in parts:
        yield from _mutable_parts(part)
