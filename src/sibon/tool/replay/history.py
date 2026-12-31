"""Arguments that fit together: objects as calls of their methods leave them, and the names and numbers that occur in them.

Fields that are chosen at random seldom belong to one state. In a warehouse made like that no order holds goods that are
there, so every call of `ship` ends with an exception. After `receive` and `reserve` there is such an order.
"""
from __future__ import annotations

import builtins
import copy
import inspect
import keyword
import random
import typing
from collections import deque
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import islice
from typing import Any

from sibon.tool.replay.contract import Contract
from sibon.tool.replay.failure import Failure
from sibon.tool.replay.instrument import decorated
from sibon.tool.replay.program import RUN_STEPS, OutOfSteps, Program, Skipped, Stop, finished
from sibon.tool.replay.values import Values, capability_of, conforms, heap_ordered, record_of, resolved

OBJECTS = 50                                    # the last ones after each method are kept, to go on from
CALLS = 6                                       # to get from one object to the next
MOST_CALLS = 15                                 # in the history of an object
CALL_STEPS = 2_000
STEPS = 1_000_000                               # of all calls together
NEW_OBJECT = 0.3
SCREENED = 1_000                                # objects for which guesses must hold
AGAIN = 0.2                                     # how often to take the other arguments from a call that failed


@dataclass(frozen=True, slots=True)
class Made:
    """An object, and the calls that made it. `init` is None if it did not come from the constructor of its class."""
    value: Any
    hint: Any
    init: tuple[Contract, list[Any]] | None
    calls: tuple[tuple[Contract, list[Any]], ...] = ()          # the arguments after the object


class Histories:
    def __init__(self, program: Program, values: Values, seed: int, share: int = 1) -> None:
        self.program = program
        self.values = values
        self.rng = random.Random(seed)
        self.objects: dict[str, dict[str, deque[Made]]] = {}    # by their class and the method that was called last
        self.methods = {cls: self._methods_of(cls) for hint in program.watching.hints
                        if (record := record_of(resolved(hint))) is not None and (cls := record[0].__name__) in program.namespace}
        self.traced = self._can_trace()
        self.made: dict[int, Made] = {}                         # the objects among the last arguments
        self.failed: list[Sequence[Any]] = []                   # arguments to try again with other objects
        self.steps = STEPS // share

    def _methods_of(self, cls: str) -> list[Contract]:
        """The public methods that change their object and take plain values."""
        names = [n for n, node in self.program.nodes.items() if n.rpartition(".")[0] == cls and not n.rpartition(".")[2].startswith("_")
                 and decorated(node, "mutating") and not decorated(node, "trusted")]
        return [c for c in map(self.program.contract, names) if all(capability_of(h) is None for h in c.hints)]

    def _can_trace(self) -> bool:
        """Whether calls can make every object that has a constructor. Anyone can make an object of a data class."""
        made = [cls for cls in self.methods if self._constructor(cls) is not None]
        hints = [h for h in self.program.watching.hints if (record := record_of(resolved(h))) is None or record[0].__name__ not in made]
        for cls in made:
            for contract in (self._constructor(cls), *self.methods[cls]):
                hints += contract.hints[contract.own and contract.name != f"{cls}.__init__":] if contract is not None else []
        return bool(made) and not any(self._constructor(cls) is not None for cls in _classes(hints))

    @property
    def whole(self) -> bool:
        """Whether calls made all objects among the last arguments that have a constructor."""
        return all(made.init is not None or self._constructor(type(made.value).__name__) is None for made in self.made.values())

    def _constructor(self, cls: str) -> Contract | None:
        name = f"{cls}.__init__"
        return self.program.contract(name) if name in self.program.nodes else None

    def arguments(self) -> Iterator[Sequence[Any]]:
        while self.program.watching.hints and self.steps > 0:
            args: list[Any] = []
            self.made = {}
            again = self.rng.choice(self.failed) if self.failed and self.rng.random() < AGAIN else None
            for i, hint in enumerate(self.program.watching.hints):
                made = self._made(hint, args)
                if made is not None:
                    self.made[i] = made
                args.append(copy.deepcopy(made.value) if made is not None else copy.deepcopy(again[i]) if again is not None else self._random(hint, args))
            yield args

    def _random(self, hint: Any, others: Sequence[Any]) -> Any:
        """A value that shares names and numbers with others."""
        self.values.present = atoms(others)
        try:
            return self.values.random(hint, self.rng)
        finally:
            self.values.present = None

    def _fitting(self, hints: Sequence[Any], *first: Any) -> list[Any]:
        args = [*first]
        for hint in hints[len(args):]:
            args.append(self._random(hint, args))
        return args

    def _made(self, hint: Any, others: Sequence[Any]) -> Made | None:
        """An object on which methods were called, or None if there is no such class."""
        record = record_of(resolved(hint))
        cls = record[0].__name__ if record is not None else ""
        if cls not in self.methods:
            return None
        known = self.objects.setdefault(cls, {})
        made = self.rng.choice(self.rng.choice([*known.values()])) if known and self.rng.random() > NEW_OBJECT else None
        if made is None or len(made.calls) >= MOST_CALLS:
            made = self._first(cls, hint, others)
        for _ in range(self.rng.randrange(CALLS + 1) if self.methods[cls] else 0):
            method = self.rng.choice(self.methods[cls])
            later = self._after(made, method, self._fitting(method.hints, made.value)[1:])
            if later is not None:
                made = later
                known.setdefault(method.name, deque(maxlen=OBJECTS)).append(made)
        return made

    def _first(self, cls: str, hint: Any, others: Sequence[Any]) -> Made:
        init = self._constructor(cls)
        for _ in range(10 if init is not None else 0):
            assert init is not None
            args = self._fitting(init.hints)
            returned, value = self._call(init, copy.deepcopy(args))
            if returned and conforms(value, hint):
                return Made(value, hint, (init, args))
        return Made(self._random(hint, others), hint, None)

    def _after(self, made: Made, method: Contract, args: list[Any]) -> Made | None:
        """The object after one more call, if the call returns."""
        now = copy.deepcopy([made.value, *args])
        if self._call(method, now)[0] and conforms(now[0], made.hint):
            return replace(made, value=now[0], calls=(*made.calls, (method, args)))
        return None

    def _call(self, method: Contract, args: list[Any]) -> tuple[bool, Any]:
        """Whether a call that the contract allows returns, and what. What is wrong with it is not the question here."""
        monitor = self.program.monitor
        monitor.begin(CALL_STEPS)
        monitor.running = True
        try:
            if not all(map(conforms, args, method.hints)) or not all(c.holds(args, *args, None) for c in method.requires):
                return False, None
            return True, finished(method.call(args))
        except (Stop, Exception):
            return False, None
        finally:
            monitor.running = False
            self.steps -= CALL_STEPS - max(monitor.steps, 0)
            if self.program.stand_ins.given:                    # the object depends on answers that a program may never get
                self.traced = False

    def screened(self, claims: Sequence[str]) -> list[int]:
        """The positions of the claims about `self`, the first argument, that hold for every object that calls made. None hold without an object."""
        names = self.program.namespace | {"is_heap": heap_ordered}      # the program can have another function of that name
        tests = {i: eval(f"lambda self: {claim}", names) for i, claim in enumerate(claims)}
        seen = 0
        for _ in islice(self.arguments(), SCREENED):
            made = self.made.get(0)
            if made is None or made.init is None:
                continue
            seen += 1
            tests = {i: test for i, test in tests.items() if _is_true(test, made.value)}
        return [*tests] if seen else []

    def simplest(self, args: Sequence[Any], failure: Failure, same: Callable[[Failure], bool]) -> tuple[str, Failure]:
        """The last call with the calls that its objects need, and how it fails."""
        args, made = [*args], {**self.made}
        for i in made:
            for at in reversed(range(len(made[i].calls))):
                fewer = self._again(made[i], made[i].calls[:at] + made[i].calls[at + 1:])
                if fewer is None:
                    continue
                changed = [*args[:i], copy.deepcopy(fewer.value), *args[i + 1:]]
                try:
                    found = next(filter(same, self.program.run(changed, RUN_STEPS)), None)
                except (Skipped, OutOfSteps):
                    continue
                if found is not None:
                    args, made[i], failure = changed, fewer, found
        return self._told(args, made), failure

    def _again(self, made: Made, calls: Sequence[tuple[Contract, list[Any]]]) -> Made | None:
        if made.init is None:
            return None
        returned, value = self._call(made.init[0], copy.deepcopy(made.init[1]))
        now: Made | None = Made(value, made.hint, made.init) if returned else None
        for method, args in calls:
            now = self._after(now, method, args) if now is not None else None
        return now

    def _told(self, args: Sequence[Any], made: dict[int, Made]) -> str:
        names: dict[int, str] = {}
        steps: list[str] = []
        for i, one in made.items():
            if one.init is None:
                continue
            name = type(one.value).__name__.lower()
            if keyword.iskeyword(name) or hasattr(builtins, name) or name in self.program.namespace:
                name += "_"
            names[i] = f"{name}{len(names) + 1}" if name in names.values() else name
            steps.append(f"{names[i]} = {one.init[0].shown(one.init[1])}")
            steps += [_awaited(method, method.shown([None, *rest], {0: names[i]})) for method, rest in one.calls]
        last = self.program.watching.shown(args, names)
        return "; ".join([*steps, _awaited(self.program.watching, last) if steps else last])


def _is_true(test: Callable[[Any], Any], value: Any) -> bool:
    try:
        return bool(test(value))
    except Exception:
        return False


def _awaited(called: Contract, text: str) -> str:
    return f"await {text}" if inspect.iscoroutinefunction(called.function) else text


def _classes(hints: Sequence[Any]) -> set[str]:
    """The classes of the objects that values of some types can contain."""
    found: set[str] = set()
    waiting = [*hints]
    while waiting:
        hint = waiting.pop()
        if isinstance(hint, list):                              # the parameters of a function
            waiting += [*hint]
            continue
        hint = resolved(hint)
        record = record_of(hint)
        if record is None:
            waiting += typing.get_args(hint)
        elif record[0].__name__ not in found:
            found.add(record[0].__name__)
            waiting += [*record[1].values(), *typing.get_args(hint)]
    return found


def atoms(values: Sequence[Any]) -> dict[type, list[Any]]:
    """The texts and numbers inside some values."""
    found: dict[type, dict[Any, None]] = {str: {}, int: {}}
    waiting = [*values]
    while waiting:
        value = waiting.pop()
        if type(value) in found:
            found[type(value)][value] = None
        elif isinstance(value, dict):
            waiting += [*value.keys(), *value.values()]
        elif isinstance(value, (list, deque, tuple, set, frozenset)):
            waiting += [*value]
        elif (record := record_of(typing.cast(Any, type(value)))) is not None:
            waiting += [getattr(value, name) for name in record[1]]
    return {kind: sorted(some) for kind, some in found.items() if some}
