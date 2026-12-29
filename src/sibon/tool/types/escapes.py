"""Exceptions that `raise` statements let out of a function although its contract does not declare them.

They become part of the contract, each for exactly its class. An operation such as `prices[name]` that could raise the
same class is still an error, and so is a call of a function that declares the exception in its own contract. A function
without parameters, such as an example, does not pass on what its calls raise.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field


@dataclass(frozen=True, slots=True, eq=False)
class Handlers:
    """The handlers of a `try` statement, each with the classes that it names."""
    each: tuple[frozenset[str], ...]

    def handler(self, exception: str) -> int | None:
        return next((i for i, classes in enumerate(self.each) if exception in classes), None)


type Tries = tuple[Handlers, ...]                           # the outermost one comes first
type Caught = tuple[Handlers, int]


@dataclass(frozen=True, slots=True)
class Exits:
    """What a function raises itself, what it calls, and what a `raise` in a handler lets out again, each with the `try`
    statements around it."""
    raised: set[tuple[str, Tries]] = field(default_factory=set[tuple[str, Tries]])
    called: set[tuple[str, Tries]] = field(default_factory=set[tuple[str, Tries]])
    again: set[tuple[Caught, Tries]] = field(default_factory=set[tuple[Caught, Tries]])


def escapes(exits: Mapping[str, Exits], declares: Callable[[str, str], bool]) -> dict[str, tuple[str, ...]]:
    """The exceptions that leave each function. `declares` says whether the contract of a function covers a class."""
    found: dict[str, set[str]] = {name: set() for name in exits}
    caught: dict[tuple[str, Caught], set[str]] = {}
    calls: dict[str, list[tuple[str, Tries]]] = {}
    again: dict[tuple[str, Caught], list[Tries]] = {}
    waiting: list[tuple[str, str, Tries]] = []              # a function, an exception, and the statements that it has to pass
    for name, each in exits.items():
        waiting += [(name, exception, tries) for exception, tries in each.raised]
        for callee, tries in each.called:
            calls.setdefault(callee, []).append((name, tries))
        for handler, tries in each.again:
            again.setdefault((name, handler), []).append(tries)
    while waiting:
        name, exception, tries = waiting.pop()
        stopped = next(((t, i) for t in reversed(tries) if (i := t.handler(exception)) is not None), None)
        if stopped is not None:
            if exception not in (some := caught.setdefault((name, stopped), set())):
                some.add(exception)
                waiting += [(name, exception, outer) for outer in again.get((name, stopped), ())]
        elif not declares(name, exception) and exception not in found[name]:
            found[name].add(exception)
            waiting += [(caller, exception, outer) for caller, outer in calls.get(name, ())]
    return {name: tuple(sorted(some)) for name, some in found.items()}
