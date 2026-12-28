# sibon: 2027
"""What stays the same. Contracts can put parts of mutable objects together, because they change nothing."""
from __future__ import annotations

from dataclasses import dataclass, field, replace

from sibon import SPEC, Mut, ensures, mutating, old, raises, requires


class Short(Exception):
    pass


@dataclass
class Store:
    stock: dict[str, int]
    log: list[str]
    name: str
    limits: tuple[int, ...] = ()

    @mutating
    def take(self, sku: str, n: int) -> None:
        if SPEC:
            raises(Short, sku not in self.stock or self.stock[sku] < n, then=self == old(self))
            ensures(self == replace(old(self), stock=self.stock, log=self.log))
            ensures(self.stock == old(self.stock) | {sku: old(self.stock)[sku] - n})
        if sku not in self.stock or self.stock[sku] < n:
            raise Short()
        self.stock[sku] -= n
        self.log.append(sku)


def twice(store: Mut[Store], sku: str) -> None:
    if SPEC:
        requires(sku in store.stock and store.stock[sku] >= 2)
        ensures(store == replace(old(store), stock=store.stock, log=store.log))
        ensures(store.name == old(store).name and store.limits == old(store).limits)
    store.take(sku, 1)
    store.take(sku, 1)


class Unknown(Exception):
    pass


@dataclass
class Teams:
    members: dict[str, list[str]] = field(default_factory=dict)
    sent: int = 0

    @mutating
    def invite(self, team: str, who: str) -> bool:
        if SPEC:
            raises(Unknown, team not in self.members, then=self == old(self))
            ensures(lambda r: r == (who not in old(self.members)[team]))
            ensures(lambda r: self.members == (old(self.members) | {team: old(self.members)[team] + [who]} if r else old(self.members)))
            ensures(lambda r: self.sent == old(self.sent) + int(r))
        if team not in self.members:
            raise Unknown()
        if who in self.members[team]:
            return False
        self.members[team].append(who)
        self.sent += 1
        return True


def one(xs: Mut[list[list[int]]]) -> None:
    if SPEC:
        requires(len(xs) > 0)
        before = old(xs)[1:]
        ensures(xs[1:] == before)
    if SPEC:
        snap = xs[:1]
        size = len(snap[0])
    xs[0].append(1)
    if SPEC:
        assert len(snap[0]) == size
        assert len(xs[0]) == size + 1
