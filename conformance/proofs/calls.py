# adder: 2027
"""Contracts about the calls of capabilities."""
from typing import Protocol

from adder import SPEC, Capability, Mut, calls, decreases, done, ensures, implies, invariant, mutating, old, raises, requires
from adder.aio import gather, gather_all


class Down(Exception):
    pass


class Bank(Capability, Protocol):
    @mutating
    def pay(self, order: str, cents: int) -> int:
        if SPEC:
            requires(cents > 0)
            raises(Down)
        raise NotImplementedError

    def rate(self) -> int:
        if SPEC:
            ensures(lambda r: r > 0)
        raise NotImplementedError


class Log(Capability, Protocol):
    @mutating
    def write(self, line: str) -> None:
        raise NotImplementedError


class Web(Capability, Protocol):
    async def get(self, url: str) -> int:
        if SPEC:
            raises(Down)
        raise NotImplementedError


def once(bank: Mut[Bank], order: str) -> int:
    if SPEC:
        raises(Down, then=len(calls(bank.pay)) == 1 and not calls(bank.pay)[0].ok and calls(bank.pay)[0].args == (order, 5))
        ensures(lambda r: len(calls(bank.pay)) == 1 and calls(bank.pay)[0].args == (order, 5) and calls(bank.pay)[0].result == r)
        ensures(calls(bank.pay)[0].ok and len(calls(bank.rate)) == 0)
    return bank.pay(order, 5)


def twice(bank: Mut[Bank], order: str) -> int:
    if SPEC:
        raises(Down, then=1 <= len(calls(bank.pay)) <= 2 and not calls(bank.pay)[-1].ok)
        ensures(len(calls(bank.pay)) == 2)
        ensures(all(c.ok and c.args[0] == order for c in calls(bank.pay)))
    first = once(bank, order)
    second = once(bank, order)
    return first + second


def retried(bank: Mut[Bank], order: str, attempts: int) -> bool:
    if SPEC:
        ensures(len(calls(bank.pay)) <= max(0, attempts))
        ensures(lambda r: r == any(c.ok for c in calls(bank.pay)))
        ensures(all(c.args == (order, 5) for c in calls(bank.pay)))
        ensures(all(not c.ok for c in calls(bank.pay)[:-1]))
    for _ in range(attempts):
        if SPEC:
            invariant(len(calls(bank.pay)) == len(done(range(attempts))))
            invariant(all(not c.ok and c.args == (order, 5) for c in calls(bank.pay)))
        try:
            once(bank, order)
        except Down:
            continue
        return True
    return False


def recursive(bank: Mut[Bank], order: str, attempts: int) -> bool:
    if SPEC:
        requires(attempts >= 0)
        ensures(len(calls(bank.pay)) <= attempts)
        ensures(lambda r: implies(r, len(calls(bank.pay)) > 0 and calls(bank.pay)[-1].ok))
        decreases(attempts)
    if attempts == 0:
        return False
    try:
        bank.pay(order, 1)
        return True
    except Down:
        return recursive(bank, order, attempts - 1)


def settled(bank: Mut[Bank], orders: tuple[str, ...]) -> int:
    if SPEC:
        raises(Down)
        ensures(len(calls(bank.pay)) == len(orders))
        ensures(all(calls(bank.pay)[i].args == (orders[i], 1) for i in range(len(orders))))
        ensures(len(calls(bank.rate)) == 0)
    total = 0
    for order in orders:
        if SPEC:
            invariant(len(calls(bank.pay)) == len(done(orders)))
            invariant(all(calls(bank.pay)[i].args == (orders[i], 1) for i in range(len(done(orders)))))
            invariant(len(calls(bank.rate)) == 0)
        got = bank.pay(order, 1)
        total += got
    return total


def cautious(bank: Mut[Bank], log: Mut[Log], order: str) -> bool:
    if SPEC:
        ensures(len(calls(log.write)) == 1 and calls(log.write)[0].args == (order,))
        ensures(lambda r: r == calls(bank.pay)[0].ok)
    log.write(order)
    if SPEC:
        assert len(calls(log.write)) == 1 and len(calls(bank.pay)) == 0
    try:
        bank.pay(order, 3)
    except Down:
        return False
    return True


def finally_logged(bank: Mut[Bank], log: Mut[Log], order: str) -> int:
    if SPEC:
        raises(Down, then=len(calls(log.write)) == 1 and len(calls(bank.pay)) == 1)
        ensures(len(calls(log.write)) == 1)
    try:
        return bank.pay(order, 3)
    finally:
        log.write(order)


def quoted(bank: Bank, again: bool) -> int:
    if SPEC:
        ensures(lambda r: r >= len(calls(bank.rate)))
        ensures(len(calls(bank.rate)) == (2 if again else 1))
    first = bank.rate()
    if again:
        second = bank.rate()
        return first + second
    return first


def compared(one: Bank, other: Bank) -> bool:
    if SPEC:
        ensures(len(calls(one.rate)) == 1 and len(calls(other.rate)) == 1)
        ensures(lambda r: r == (calls(one.rate)[0].result == calls(other.rate)[0].result))
    a = one.rate()
    b = other.rate()
    return a == b


def quiet(bank: Mut[Bank], orders: list[str]) -> int:
    if SPEC:
        ensures(len(calls(bank.pay)) == 0)
        ensures(lambda r: r == len(orders))
    return len(orders)


def paid_once(bank: Mut[Bank], paid: Mut[dict[str, int]], order: str) -> bool:
    """An order that was paid is not paid again, and it counts as paid only if the bank said so."""
    if SPEC:
        ensures(implies(order in old(paid), len(calls(bank.pay)) == 0 and paid == old(paid)))
        ensures(lambda r: r == (order in paid))
        ensures(lambda r: implies(r and order not in old(paid), len(calls(bank.pay)) == 1 and calls(bank.pay)[0].result == paid[order]))
    if order in paid:
        return True
    try:
        receipt = bank.pay(order, 1)
    except Down:
        return False
    paid[order] = receipt
    return True


async def fetched(web: Web, url: str) -> int:
    if SPEC:
        raises(Down)
        ensures(lambda r: len(calls(web.get)) == 1 and calls(web.get)[0].args == (url,) and calls(web.get)[0].result == r)
    return await web.get(url)


async def fetched_twice(web: Web, url: str) -> int:
    if SPEC:
        raises(Down)
        ensures(len(calls(web.get)) == 2 and all(c.args == (url,) for c in calls(web.get)))
    first = await fetched(web, url)
    second = await fetched(web, url)
    return first + second


async def separate(one: Web, other: Web) -> int:
    if SPEC:
        raises(Down)
        ensures(len(calls(one.get)) == 1 and calls(one.get)[0].args == ("a",))
        ensures(len(calls(other.get)) == 1 and calls(other.get)[0].args == ("b",))
    a, b = await gather(fetched(one, "a"), fetched(other, "b"))
    return a + b


async def first_alone(web: Web, urls: tuple[str, ...]) -> int:
    if SPEC:
        raises(Down)
        ensures(calls(web.get)[0].args == ("first",))
    first = await web.get("first")
    others = await gather_all((fetched(web, u) for u in urls), limit=4)
    return first + sum(others)
