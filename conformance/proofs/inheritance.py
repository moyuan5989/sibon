# sibon: 2027
"""Classes with a base: every function is proved."""
from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from typing import Self, override

from sibon import SPEC, Mut, ensures, implies, invariant, mutating, old, raises, requires


class Shape(ABC):
    @abstractmethod
    def area(self) -> int:
        if SPEC:
            ensures(lambda r: r >= 0)

    @property
    @abstractmethod
    def corners(self) -> int: ...

    def label(self) -> str:
        return f"{self.corners} corners" if self.corners < 5 else "round"

    def fits(self, limit: int) -> bool:
        if SPEC:
            ensures(lambda r: r == (self.area() <= limit))
        return self.area() <= limit

    @staticmethod
    def unit() -> Shape:
        if SPEC:
            ensures(lambda r: r.area() == 1)
        return Square(1)


@dataclass(frozen=True, slots=True)
class Square(Shape):
    side: int

    def area(self) -> int:
        if SPEC:
            ensures(lambda r: r == self.side * self.side)
        return self.side * self.side

    @property
    def corners(self) -> int:
        if SPEC:
            ensures(lambda r: r == 4)
        return 4


@dataclass(frozen=True, slots=True)
class Dot(Shape):
    @override
    def area(self) -> int:
        return 0

    @property
    def corners(self) -> int:
        return 9

    def label(self) -> str:
        return "dot"


def total(shapes: list[Shape]) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    result = 0
    for shape in shapes:
        if SPEC:
            invariant(result >= 0)
        result += shape.area()
    return result


def side(shape: Shape) -> int:
    if SPEC:
        ensures(lambda r: implies(isinstance(shape, Dot), r == 0))
    match shape:
        case Square(n):
            return n
        case Dot():
            return 0


def unit_area() -> int:
    if SPEC:
        ensures(lambda r: r == 1)
    unit = Shape.unit()
    return unit.area()


@dataclass(slots=True)
class Account:
    owner: str
    balance: int = 0

    @invariant
    def solvent(self) -> bool:
        return self.balance >= 0

    @mutating
    def put(self, amount: int) -> None:
        if SPEC:
            requires(amount >= 0)
            ensures(self.balance == old(self.balance) + amount)
        self.balance += amount

    @mutating
    def take(self, amount: int) -> None:
        if SPEC:
            requires(amount >= 0)
            raises(ValueError, amount > self.balance)
            ensures(self.balance == old(self.balance) - amount)
        if amount > self.balance:
            raise ValueError("not enough")
        self.balance -= amount

    @classmethod
    def fresh(cls, owner: str) -> Self:
        if SPEC:
            ensures(lambda r: r.balance == 0 and r.owner == owner)
        return cls(owner)


@dataclass(slots=True)
class Savings(Account):
    rate: int = 1
    paid: list[int] = field(default_factory=list)

    @invariant
    def positive(self) -> bool:
        return self.rate > 0

    @mutating
    def pay(self) -> None:
        if SPEC:
            ensures(self.balance >= old(self.balance))
        interest = self.balance * self.rate // 100
        self.put(interest)
        self.paid.append(interest)


class Joint(Savings):
    def both(self) -> str:
        return self.owner + " and partner"


def refund(account: Mut[Account], amount: int) -> None:
    if SPEC:
        requires(amount >= 0)
        ensures(account.balance == old(account.balance) + amount)
    account.put(amount)


def move(a: Mut[Account], b: Mut[Savings], amount: int) -> bool:
    if SPEC:
        requires(amount >= 0)
        ensures(a.balance + b.balance == old(a.balance) + old(b.balance))
    if amount > a.balance:
        return False
    a.take(amount)
    b.put(amount)
    return True


def opened() -> bool:
    if SPEC:
        ensures(lambda r: not r)
    return Joint.fresh("a") == Joint("b", rate=2)


def kinds(accounts: list[Account]) -> int:
    if SPEC:
        ensures(lambda r: 0 <= r)
    count = 0
    for a in accounts:
        if SPEC:
            invariant(count >= 0)
        if isinstance(a, Savings):
            count += len(a.paid)
    return count


def name(account: Account) -> str:
    if SPEC:
        ensures(lambda r: r == account.owner)
    match account:
        case Savings(owner, balance) if balance > 100:
            return owner
        case Account(owner=owner):
            return owner


def rename(account: Mut[Account], owner: str) -> None:
    if SPEC:
        ensures(account.owner == owner and account.balance == old(account.balance))
    account.owner = owner


def moved_in(savings: Mut[Savings], amount: int) -> int:
    if SPEC:
        requires(amount >= 0)
        ensures(lambda r: r == old(savings.balance) + amount)
    refund(savings, amount)
    rename(savings, "both")
    savings.paid.append(amount)
    if len(savings.paid) > 9:
        savings.rate += 1
    return savings.balance
