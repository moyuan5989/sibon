# sibon: 2027
"""Classes with an `__init__` of their own."""
from __future__ import annotations

from dataclasses import dataclass, field

from sibon import SPEC, Mut, Own, clone, ensures, invariant, mutating, old, raises, requires


class Account:
    """The constructor checks its arguments."""

    def __init__(self, owner: str, balance: int = 0) -> None:
        if SPEC:
            raises(ValueError, balance < 0)
            ensures(self.owner == owner and self.balance == balance and self.history == [])
        if balance < 0:
            raise ValueError("negative balance")
        self.owner = owner
        self.balance = balance
        self.history: list[tuple[str, int]] = []

    @invariant
    def solvent(self) -> bool:
        return self.balance >= 0

    @mutating
    def deposit(self, amount: int) -> None:
        if SPEC:
            raises(ValueError, amount <= 0)
            ensures(self.balance == old(self.balance) + amount and self.owner == old(self.owner))
            ensures(self.history == old(self.history) + [("deposit", amount)])
        if amount <= 0:
            raise ValueError("amount must be positive")
        self.balance += amount
        self.history.append(("deposit", amount))


class Bank:
    def __init__(self) -> None:
        self.accounts: dict[str, Account] = {}
        self.count = 0

    @mutating
    def open(self, name: str) -> bool:
        if SPEC:
            ensures(lambda r: r == (name not in old(self.accounts)) and name in self.accounts)
        if name in self.accounts:
            return False
        self.accounts[name] = Account(name)
        self.count += 1
        return True


class Span:
    """Every way through `__init__` gives a value to every field."""
    lo: int
    hi: int

    def __init__(self, a: int, b: int) -> None:
        if SPEC:
            ensures(self.lo == min(a, b) and self.hi == max(a, b))
        if a <= b:
            self.lo = a
            self.hi = b
            return
        self.lo, self.hi = b, a

    @property
    def width(self) -> int:
        if SPEC:
            ensures(lambda r: r == self.hi - self.lo)
        return self.hi - self.lo


class Squares:
    """The constructor computes a field with a loop, and uses it before the object is complete."""

    def __init__(self, n: int) -> None:
        if SPEC:
            requires(n >= 0)
            ensures(len(self.values) == n and self.last == n)
        self.values: list[int] = []
        for i in range(n):
            if SPEC:
                invariant(len(self.values) == i)
            self.values.append(i * i)
        self.last = len(self.values)


class Node:
    def __init__(self, value: int, rest: Own[list[int]]) -> None:
        if SPEC:
            ensures(self.value == value and self.rest == old(rest) + [value] and self.next is None)
        self.value = value
        rest.append(value)
        self.rest = rest
        self.next: Node | None = None


class Counter:
    def __init__(self, start: int = 3) -> None:
        if SPEC:
            ensures(self.n == start)
        self.n = start


@dataclass
class Holder:
    counter: Counter = field(default_factory=Counter)


def deposit() -> int:
    if SPEC:
        ensures(lambda r: r == 5)
    account = Account("ann", balance=3)
    account.deposit(2)
    return account.balance


def nodes() -> int:
    if SPEC:
        ensures(lambda r: r == 7)
    node = Node(1, [2, 3])
    node.next = Node(4, [])
    return len(node.rest) + (node.next.value if node.next is not None else 0)


def held() -> int:
    if SPEC:
        ensures(lambda r: r == 3)
    return Holder().counter.n


def separate(c: Counter) -> int:
    if SPEC:
        ensures(lambda r: r == c.n)
    other = clone(c)
    other.n += 1
    return c.n


def advance(c: Mut[Counter]) -> None:
    if SPEC:
        ensures(c.n == old(c.n) + 1)
    c.n += 1


def width(a: int, b: int) -> int:
    if SPEC:
        ensures(lambda r: r == abs(a - b))
    return Span(a, b).width


def is_three(c: Counter) -> bool:
    if SPEC:
        ensures(lambda r: r == (c.n == 3))
    match c:
        case Counter(n=3):
            return True
        case _:
            return False


def many(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == n)
    return Squares(n).last
