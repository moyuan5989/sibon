# sibon: 2027
"""Properties and class methods: every function is proved."""
from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Self

from sibon import SPEC, Mut, ensures, invariant, mutating, old, raises, requires


class Unit(Enum):
    GRAM = 1
    KILO = 1000

    @property
    def factor(self) -> int:
        if SPEC:
            ensures(lambda r: r >= 1)
        return self.value

    @classmethod
    def default(cls) -> Self:
        if SPEC:
            ensures(lambda r: r == Unit.GRAM)
        return cls.GRAM


@dataclass(frozen=True, slots=True)
class Weight:
    count: int
    unit: Unit

    @classmethod
    def of(cls, count: int) -> Self:
        if SPEC:
            requires(count >= 0)
            ensures(lambda r: r.count == count and r.grams == count)
        return cls(count, Unit.default())

    @property
    def grams(self) -> int:
        if SPEC:
            ensures(lambda r: r == self.count * self.unit.factor)
        return self.count * self.unit.factor


@dataclass(slots=True)
class Cart:
    items: list[Weight] = field(default_factory=list)

    @invariant
    def ok(self) -> bool:
        return all(w.grams >= 0 for w in self.items)

    @property
    def size(self) -> int:
        if SPEC:
            ensures(lambda r: r == len(self.items))
        return len(self.items)

    @property
    def last(self) -> Weight:
        if SPEC:
            ensures(lambda r: r == self.items[-1])
            raises(ValueError, self.size == 0)
        if self.size == 0:
            raise ValueError("empty")
        return self.items[-1]

    @property
    def copy(self) -> list[Weight]:
        return list(self.items)

    @mutating
    def add(self, w: Weight) -> None:
        if SPEC:
            requires(w.grams >= 0)
            ensures(self.items == old(self.items) + [w])
        self.items.append(w)


def weigh(c: Mut[Cart], n: int) -> int:
    if SPEC:
        requires(n > 0)
        ensures(lambda r: r == n)
    c.add(Weight.of(n))
    return c.last.grams



def last_or_nothing(c: Cart) -> int:
    if SPEC:
        ensures(lambda r: r == (c.last.grams if c.size > 0 else 0) and r >= 0)
    return c.last.grams if c.size > 0 else 0
