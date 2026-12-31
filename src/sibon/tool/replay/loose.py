"""Contracts that say too little: after a run, look for another outcome that the contract allows for the same arguments.

A proof only shows that a function does what its contract says. If the contract of `largest` also allows 0 for `[3]`, then
so does the proof. Contracts can be evaluated, so it is enough to try outcomes that are close to the real one.
"""
from __future__ import annotations

import dataclasses
import enum
from collections import defaultdict, deque
from collections.abc import Iterator, Mapping, Sequence
from itertools import chain, islice
from typing import Any, cast

from sibon.tool.replay.contract import Clause, literal, shown
from sibon.tool.replay.program import OutOfSteps, Program, Skipped, Stop
from sibon.tool.replay.values import NoValues, Undecided, Values, capability_of, conforms, maker
from sibon.tool.surface.agree import complete

OTHERS = 60                                     # outcomes to try after a run
STEPS = 20_000                                  # to evaluate the contract for one of them


def near(value: Any) -> Iterator[Any]:
    """Values of the same type that are a little different. Wrong answers of programs often look like these."""
    kind = cast(Any, type(value))
    if kind is bool:
        yield not value
    elif isinstance(value, enum.Enum):
        yield from (m for m in kind if m is not value)
    elif kind is int:
        yield from (0, value + 1, value - 1, -value)
    elif kind is str:
        yield from ("", value + "a", value[:-1], value[::-1], value[:-1] + "a", value[1:])
    elif kind in (list, tuple):
        yield from (kind(), value[:-1], value[1:], value + value[-1:], value[::-1])
        yield from (kind([*value[:i], value[i + 1], value[i], *value[i + 2:]]) for i in range(len(value) - 1))
        for i, item in enumerate(value):
            yield from (kind([*value[:i], other, *value[i + 1:]]) for other in near(item))
    elif kind is deque:
        yield from map(deque, near(list(value)))
    elif kind is defaultdict:
        yield from (defaultdict(value.default_factory, other) for other in near(dict(value)))
    elif kind is dict:
        yield {}
        for key, item in value.items():
            yield {k: v for k, v in value.items() if k != key}
            yield from ({**value, key: other} for other in near(item))
            yield from ({**value, other: item} for other in near(key) if other not in value)
    elif kind in (set, frozenset):
        yield kind()
        for item in sorted(value, key=literal):                 # the order of a set is another one in every process
            yield value - {item}
            yield from (value | {other} for other in near(item))
    elif dataclasses.is_dataclass(value):
        for field in dataclasses.fields(value):
            for other in near(getattr(value, field.name)):
                yield maker(type(value))(*(other if f is field else getattr(value, f.name) for f in dataclasses.fields(value)))


class Loose:
    def __init__(self, program: Program, values: Values, kept: Mapping[str, Sequence[str]]) -> None:
        """`kept`: the fields of the parameters that the function cannot change."""
        self.program = program
        self.contract = program.watching
        self.values = values
        said = len(self.contract.ensures) - program.name.endswith(".__len__")       # that one always has a clause
        self.changed = [i for i in self.contract.changed if capability_of(self.contract.hints[i]) is None]
        # A class that follows a model can keep its fields as it likes.
        self.applies = not self.contract.trusted and complete(program.nodes[program.name]) is None and (said > 0 or bool(self.changed))
        self.kept = {i: kept.get(self.contract.params[i], ()) for i in self.changed}
        self.compared = 0                                       # runs

    def other(self, args: Sequence[Any]) -> str | None:
        """What the contract allows as well for these arguments, and for the answers that capabilities gave."""
        program = self.program
        try:
            if program.run(args) or program.stand_ins.of_functions:         # a contract can seldom say what those answered
                return None
        except (Skipped, OutOfSteps):
            return None
        self.compared += 1
        answers = program.stand_ins.described()
        if (found := self._other()) is not None and answers:
            return f"{found}, if {answers}"
        return found

    def _other(self) -> str | None:
        program, contract = self.program, self.contract
        before, now, result, error = program.given, program.now, program.result, program.error
        said = [r.then for r in contract.raises if error is not None and r.covers(error) and (r.condition is None or r.condition.holds(before, *before, None))]
        clauses = contract.ensures if error is None else [c for c in said if c is not None]
        end = f"returns {shown(result)}" if error is None else f"raises {shown(error)}"
        if error is None and contract.result is not type(None):
            for value in islice(chain(near(result), self._simple()), OTHERS):
                if value != result and self._allows(clauses, before, now, value):
                    one, two = _apart(result, value)
                    return f"returns {one}; the contract also allows {two}"
        for i in self.changed if None not in said else ():      # without `then=`, nothing has changed
            others = (v for v in chain((before[i],), near(now[i])) if all(getattr(v, n) == getattr(now[i], n) for n in self.kept[i]))
            for value in islice(others, OTHERS):                # first: nothing has changed
                if value != now[i] and self._allows(clauses, before, [*now[:i], value, *now[i + 1:]], result if error is None else error):
                    name, (one, two) = contract.params[i], _apart(now[i], value)
                    return f"{f'{end} and ' if result is not None or error is not None else ''}leaves {name} = {one}" \
                           f"; the contract also allows {name} = {two}"
        return None

    def _simple(self) -> Iterator[Any]:
        try:
            for size in range(3):
                yield from self.values.of_size(self.contract.result, size)
        except NoValues:
            return

    def _allows(self, clauses: Sequence[Clause], before: list[Any], now: list[Any], value: Any) -> bool:
        contract, monitor, answers = self.contract, self.program.monitor, len(self.program.stand_ins.given)
        monitor.again(STEPS)
        monitor.running = True
        try:
            return all(map(conforms, now, contract.hints)) and (isinstance(value, Exception) or conforms(value, contract.result)) \
                and all(c.holds(before, *now, value) for c in clauses) and not monitor.failures and len(self.program.stand_ins.given) == answers
        except (Exception, Stop, Undecided):                    # a clause that is not defined allows nothing
            return False
        finally:
            monitor.running = False


def _apart(one: Any, two: Any) -> tuple[str, str]:
    """Both values as text, in full if their beginnings are the same."""
    short = shown(one), shown(two)
    return short if short[0] != short[1] else (literal(one), literal(two))
