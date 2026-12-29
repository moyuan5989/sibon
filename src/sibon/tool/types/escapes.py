"""Exceptions that `raise` statements let out of a function although its contract does not declare them.

They become part of the contract, each for exactly its class. An operation such as `prices[name]` that could raise the
same class is still an error, and so is a call of a function that declares the exception in its own contract.
"""
from __future__ import annotations

import ast
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Handlers:
    """The handlers of a `try` statement: the classes that each one names, and whether it raises the exception again."""
    each: tuple[tuple[frozenset[str], bool], ...]

    def stop(self, exception: str) -> bool:
        return next((not again for classes, again in self.each if exception in classes), False)


@dataclass(frozen=True, slots=True)
class Exits:
    """What a function raises itself and what it calls, each with the `try` statements around it."""
    raised: set[tuple[str, tuple[Handlers, ...]]]
    called: set[tuple[str, tuple[Handlers, ...]]]


def raises_again(handler: ast.ExceptHandler) -> bool:
    return any(isinstance(s, ast.Raise) and s.exc is None for s in _own(handler.body))


def _own(statements: Sequence[ast.AST]) -> Iterator[ast.AST]:
    """Everything in a handler that is not in another one."""
    for node in statements:
        yield node
        if not isinstance(node, ast.ExceptHandler):
            yield from _own([*ast.iter_child_nodes(node)])


def escapes(exits: Mapping[str, Exits], declares: Callable[[str, str], bool]) -> dict[str, tuple[str, ...]]:
    """The exceptions that leave each function. `declares` says whether the contract of a function covers a class."""
    found: dict[str, set[str]] = {name: set() for name in exits}

    def let_out(name: str, exception: str, tries: Sequence[Handlers]) -> bool:
        return not declares(name, exception) and not any(t.stop(exception) for t in tries)

    for name, each in exits.items():
        found[name] |= {e for e, tries in each.raised if let_out(name, e, tries)}
    count = -1
    while count != (count := sum(map(len, found.values()))):
        for name, each in exits.items():
            found[name] |= {e for callee, tries in each.called for e in found.get(callee, ()) if let_out(name, e, tries)}
    return {name: tuple(sorted(some)) for name, some in found.items()}
