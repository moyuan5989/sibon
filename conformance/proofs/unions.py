# sibon: 2027
"""Members of a union of classes: every function is proved."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from sibon import SPEC, Mut, done, ensures, implies, invariant, mutating, old, raises, requires


@dataclass(frozen=True, slots=True)
class Square:
    name: str
    side: int

    def area(self) -> int:
        if SPEC:
            ensures(lambda r: r == self.side * self.side)
        return self.side * self.side

    def scaled(self, by: int) -> Square:
        if SPEC:
            ensures(lambda r: r.side == self.side * by)
        return Square(self.name, self.side * by)

    def __lt__(self, limit: int) -> bool:
        if SPEC:
            ensures(lambda r: r == (self.side * self.side < limit))
        return self.area() < limit

    @property
    def corners(self) -> int:
        return 4


@dataclass(frozen=True, slots=True)
class Strip:
    name: str
    width: int
    height: int

    def area(self) -> int:
        if SPEC:
            raises(ValueError, self.width < 0)
            ensures(lambda r: r == self.width * self.height)
        if self.width < 0:
            raise ValueError("a negative width")
        return self.width * self.height

    def __lt__(self, limit: int) -> bool:
        if SPEC:
            ensures(lambda r: r == (self.width * self.height < limit))
        return self.width * self.height < limit

    @property
    def corners(self) -> int:
        return 4


type Shape = Square | Strip


def label(s: Shape) -> str:
    if SPEC:
        ensures(lambda r: r == s.name + "!")
    return s.name + "!"


def area(s: Shape) -> int:
    if SPEC:
        requires(implies(isinstance(s, Strip), s.width >= 0))
        ensures(lambda r: implies(isinstance(s, Square), r >= 0))
    return s.area()


def area_or_zero(s: Shape) -> int:
    if SPEC:
        ensures(lambda r: implies(isinstance(s, Square), r == s.area()))
    try:
        return s.area()
    except ValueError:
        return 0


def small(s: Shape) -> bool:
    if SPEC:
        ensures(lambda r: implies(isinstance(s, Square) and r, s.side != 10))
    return s < 100 and s.corners == 4


def longest(shapes: list[Shape]) -> int:
    if SPEC:
        ensures(lambda r: all(len(s.name) <= r for s in shapes))
    best = 0
    for s in shapes:
        if SPEC:
            invariant(all(len(s.name) <= best for s in done(shapes)))
        if len(s.name) > best:
            best = len(s.name)
    return best


@dataclass(slots=True)
class Up:
    n: int = 0

    @mutating
    def step(self, by: int) -> None:
        if SPEC:
            ensures(self.n == old(self.n) + by)
        self.n += by


@dataclass(slots=True)
class Down:
    n: int = 0
    lowest: int = 0

    @mutating
    def step(self, by: int) -> None:
        if SPEC:
            ensures(self.n == old(self.n) - by)
        self.n -= by
        self.lowest = min(self.lowest, self.n)


def twice(c: Mut[Up | Down], by: int) -> None:
    if SPEC:
        ensures(implies(isinstance(c, Up), c.n == old(c.n) + 2 * by))
        ensures(implies(isinstance(c, Down), c.n == old(c.n) - 2 * by))
    c.step(by)
    c.step(by)


class Suit(Enum):
    HEARTS = 1
    SPADES = 2

    def red(self) -> bool:
        return self is Suit.HEARTS


class Joker(Enum):
    BIG = 1

    def red(self) -> bool:
        return True


def red(card: Suit | Joker) -> bool:
    if SPEC:
        ensures(lambda r: implies(isinstance(card, Joker), r))
    return card.red()
