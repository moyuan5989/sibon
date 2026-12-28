# sibon: 2027
"""Records, unions, exceptions and text: every function is proved."""
from dataclasses import dataclass, replace
from typing import Annotated, assert_never

from annotated_types import Ge

from sibon import SPEC, Mut, ensures, implies, invariant, old, raises, requires


@dataclass(frozen=True, slots=True)
class Account:
    owner: str
    balance: Annotated[int, Ge(0)]

    def can_pay(self, amount: int) -> bool:
        return amount <= self.balance


@dataclass(frozen=True, slots=True)
class Circle:
    radius: int


@dataclass(frozen=True, slots=True)
class Box:
    width: int
    height: int


type Shape = Circle | Box


@dataclass(eq=False)
class Overdrawn(Exception):
    missing: int


class Refused(Exception):
    pass


def withdraw(account: Account, amount: int) -> Account:
    if SPEC:
        requires(amount >= 0)
        raises(Overdrawn, amount > account.balance, then=lambda e: e.missing == amount - account.balance)
        ensures(lambda r: r.balance + amount == account.balance and r.owner == account.owner)
    if not account.can_pay(amount):
        raise Overdrawn(amount - account.balance)
    return replace(account, balance=account.balance - amount)


def withdraw_up_to(account: Account, amount: int) -> tuple[Account, int]:
    if SPEC:
        requires(amount >= 0)
        ensures(lambda r: r[0].balance + r[1] == account.balance)
        ensures(lambda r: 0 <= r[1] <= amount)
    try:
        return withdraw(account, amount), amount
    except Overdrawn as error:
        paid = amount - error.missing
        return withdraw(account, paid), paid


def total(accounts: tuple[Account, ...]) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    acc = 0
    for account in accounts:
        if SPEC:
            invariant(acc >= 0)
        acc += account.balance
    return acc


def area(shape: Shape) -> int:
    if SPEC:
        requires(not isinstance(shape, Box) or (shape.width >= 0 and shape.height >= 0))
        ensures(lambda r: r >= 0)
    match shape:
        case Circle(radius=r):
            return 3 * r * r
        case Box(width=w, height=h):
            return w * h
        case _:
            assert_never(shape)


def flat(shape: Shape) -> bool:
    if SPEC:
        ensures(lambda r: implies(r, isinstance(shape, Box)))
    match shape:
        case Box(width=0) | Box(height=0):
            return True
        case Box(width=w) if w < 0:
            return True
        case _:
            return False


def first_or(xs: tuple[int, ...] | None, default: int) -> int:
    if SPEC:
        ensures(lambda r: implies(xs is None, r == default))
    if xs is None or len(xs) == 0:
        return default
    return xs[0]


def guarded(log: Mut[list[str]], n: int) -> int:
    if SPEC:
        raises(Refused, n < 0, then=lambda e: len(log) == len(old(log)) + 1)
        raises(ZeroDivisionError, n == 0, then=lambda e: len(log) == len(old(log)) + 1)
        ensures(len(log) == len(old(log)) + 1)
    try:
        if n < 0:
            raise Refused
        return 100 // n
    finally:
        log.append("done")


def both(a: int, b: int) -> int:
    if SPEC:
        ensures(lambda r: r in (0, 1, 2))
    log: list[str] = []
    try:
        guarded(log, a)
        guarded(log, b)
    except Refused:
        return 0
    except ZeroDivisionError:
        return 1
    assert len(log) == 2
    return 2


def logged(log: Mut[list[int]], n: int) -> int:
    if SPEC:
        raises(ZeroDivisionError, n == 0, then=lambda e: len(log) == len(old(log)) + 1)
    try:
        return 10 // n
    finally:
        log.append(n)


def pick(xs: tuple[int, ...], i: int, n: int) -> int:
    """Both conditions can hold. Which exception is raised then is not part of the contract."""
    if SPEC:
        raises(IndexError, not 0 <= i < len(xs))
        raises(ZeroDivisionError, n == 0)
    if n == 0:
        raise ZeroDivisionError
    if i < 0:
        raise IndexError
    return xs[i] // n


def pick_or(xs: tuple[int, ...], i: int, n: int, default: int) -> int:
    if SPEC:
        ensures(lambda r: implies(not 0 <= i < len(xs) or n == 0, r == default))
    try:
        return pick(xs, i, n)
    except IndexError:
        return default
    except ZeroDivisionError:
        if 0 <= i < len(xs) and xs[i] == 0:
            return default
        return default


def label(name: str, n: int) -> str:
    if SPEC:
        requires(-1000 < n < 1000)
        ensures(lambda r: len(r) > len(name))
        ensures(lambda r: r.startswith(name))
    return name + ": " + str(n)


def initials(names: tuple[str, ...]) -> list[str]:
    if SPEC:
        requires(all(len(n) > 0 for n in names))
        ensures(lambda r: len(r) == len(names))
        ensures(lambda r: all(len(c) == 1 for c in r))
    return [n[0] for n in names]


def code(c: str) -> int:
    if SPEC:
        requires(len(c) == 1)
        ensures(lambda r: r >= 0)
    return ord(c)


def letter(n: int) -> str:
    if SPEC:
        ensures(lambda r: len(r) == 1)
    if 0 <= n < 26:
        return chr(ord("a") + n)
    return "?"


def earlier(a: str, b: str) -> str:
    if SPEC:
        ensures(lambda r: r <= a and r <= b)
    return a if a < b else b


def upper(c: str) -> str:
    if SPEC:
        requires(len(c) == 1 and "a" <= c <= "z")
        ensures(lambda r: len(r) == 1 and "A" <= r <= "Z")
    return chr(ord(c) - ord("a") + ord("A"))
