# sibon: 2027
"""Special methods: every function is proved."""
from __future__ import annotations

from dataclasses import dataclass, field

from sibon import SPEC, Mut, done, ensures, invariant, mutating, old, raises, requires


@dataclass(frozen=True, slots=True)
class Money:
    cents: int

    def __add__(self, other: Money) -> Money:
        if SPEC:
            ensures(lambda r: r.cents == self.cents + other.cents)
        return Money(self.cents + other.cents)

    def __sub__(self, other: Money) -> Money:
        if SPEC:
            ensures(lambda r: r.cents == self.cents - other.cents)
        return self + -other

    def __mul__(self, n: int) -> Money:
        if SPEC:
            ensures(lambda r: r.cents == self.cents * n)
        return Money(self.cents * n)

    def __neg__(self) -> Money:
        if SPEC:
            ensures(lambda r: r.cents == -self.cents)
        return Money(-self.cents)

    def __lt__(self, other: Money) -> bool:
        if SPEC:
            ensures(lambda r: r == (self.cents < other.cents))
        return self.cents < other.cents

    def __str__(self) -> str:
        if SPEC:
            requires(0 <= self.cents < 10**9)
        return f"{self.cents // 100}.{self.cents % 100:02}"


@dataclass(slots=True)
class Purse:
    coins: list[Money] = field(default_factory=list)
    spent: Money = Money(0)

    def __len__(self) -> int:
        if SPEC:
            ensures(lambda r: r == len(self.coins))
        return len(self.coins)

    def __contains__(self, coin: Money) -> bool:
        if SPEC:
            ensures(lambda r: r == (coin in self.coins))
        return coin in self.coins

    def __getitem__(self, i: int) -> Money:
        if SPEC:
            ensures(lambda r: r == self.coins[i])
            raises(IndexError, not -len(self) <= i < len(self))
        return self.coins[i]

    @mutating
    def pay(self, coin: Money) -> None:
        if SPEC:
            ensures(self.spent.cents == old(self.spent.cents) + coin.cents)
            ensures(len(self) == len(old(self)) - 1)
            raises(ValueError, coin not in self)
        if coin not in self:
            raise ValueError("no such coin")
        self.coins.remove(coin)
        self.spent += coin


def total(purse: Purse) -> Money:
    if SPEC:
        ensures(lambda r: r.cents == sum(c.cents for c in purse.coins))
    result = Money(0)
    for coin in purse.coins:
        if SPEC:
            invariant(result.cents == sum(c.cents for c in done(purse.coins)))
        result += coin
    return result


def larger(a: Money, b: Money) -> Money:
    if SPEC:
        ensures(lambda r: r.cents == max(a.cents, b.cents))
    return b if a < b else a


def change(purse: Mut[Purse], price: Money) -> str:
    if SPEC:
        requires(len(purse) > 0 and 0 <= price.cents < 10**6 and all(0 < c.cents < 10**6 for c in purse.coins))
    coin = purse[0]
    if coin < price:
        return "0.00"
    purse.pay(coin)
    return f"{coin - price}" + str(price)
