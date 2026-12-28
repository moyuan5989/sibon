# sibon: 2027
"""Warehouse stock with reservations."""
from collections.abc import Sequence
from dataclasses import dataclass

from sibon import SPEC, Mut, done, ensures, ghost, implies, invariant, mutating, old, raises, requires


class OutOfStock(Exception):
    pass


@dataclass(slots=True)
class Inventory:
    stock: dict[str, int]

    @invariant
    def never_negative(self) -> bool:
        return all(n >= 0 for n in self.stock.values())

    def available(self, sku: str) -> int:
        if SPEC:
            ensures(lambda r: r == self.stock.get(sku, 0) and r >= 0)
        return self.stock.get(sku, 0)

    @mutating
    def receive(self, sku: str, n: int) -> None:
        if SPEC:
            requires(n >= 0)
            ensures(self.stock == old(self.stock) | {sku: old(self.available(sku)) + n})
        self.stock[sku] = self.available(sku) + n

    @mutating
    def remove(self, sku: str, n: int) -> None:
        if SPEC:
            requires(n >= 0)
            raises(OutOfStock, self.available(sku) < n, then=self.stock == old(self.stock))
            ensures(self.stock == old(self.stock) | {sku: old(self.available(sku)) - n})
        if self.available(sku) < n:
            raise OutOfStock()
        self.stock[sku] = self.available(sku) - n


@ghost
def ordered(order: Sequence[tuple[str, int]], sku: str) -> int:
    """How much of an article an order asks for."""
    return 0 if len(order) == 0 else ordered(order[:-1], sku) + (order[-1][1] if order[-1][0] == sku else 0)


def total(order: Sequence[tuple[str, int]]) -> dict[str, int]:
    if SPEC:
        requires(all(n > 0 for _, n in order))
        ensures(lambda need: all(n > 0 and n == ordered(order, s) for s, n in need.items()))
        ensures(lambda need: all(s in need for s, _ in order) and all(any(s == t for t, _ in order) for s in need))
    need: dict[str, int] = {}
    for sku, n in order:
        if SPEC:
            invariant(all(v > 0 and v == ordered(done(order), s) for s, v in need.items()))
            invariant(all(need.get(s, 0) == ordered(done(order), s) for s, _ in order))
            invariant(all(s in need for s, _ in done(order)) and all(any(s == t for t, _ in done(order)) for s in need))
        need[sku] = need.get(sku, 0) + n
    return need


def ship(inv: Mut[Inventory], order: Sequence[tuple[str, int]]) -> bool:
    """Ship everything or nothing."""
    if SPEC:
        requires(all(n > 0 for _, n in order))
        ensures(lambda ok: ok == all(old(inv).available(s) >= ordered(order, s) for s, _ in order))
        ensures(lambda ok: ok or inv.stock == old(inv).stock)
        ensures(lambda ok: implies(ok, all(inv.available(s) == old(inv).available(s) - ordered(order, s) for s, _ in order)))
    need = total(order)
    if any(inv.available(s) < n for s, n in need.items()):
        return False
    for sku, n in need.items():
        if SPEC:
            invariant(all(inv.available(s) == old(inv).available(s) - (m if s in {k for k, _ in done(need.items())} else 0)
                          for s, m in need.items()))
        inv.stock[sku] = inv.available(sku) - n
    return True
