# adder: 2027
"""Warehouse stock with reservations."""
from dataclasses import dataclass

from adder import SPEC, Mut, ensures, invariant, mutating, old, raises, requires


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
            ensures(lambda r: r >= 0)
        return self.stock.get(sku, 0)

    @mutating
    def receive(self, sku: str, n: int) -> None:
        if SPEC:
            requires(n >= 0)
            ensures(self.available(sku) == old(self.available(sku)) + n)
        self.stock[sku] = self.available(sku) + n

    @mutating
    def remove(self, sku: str, n: int) -> None:
        if SPEC:
            requires(n >= 0)
            raises(OutOfStock, self.available(sku) < n)
            ensures(self.available(sku) == old(self.available(sku)) - n)
        if self.available(sku) < n:
            raise OutOfStock()
        self.stock[sku] = self.available(sku) - n


def ship(inv: Mut[Inventory], order: list[tuple[str, int]]) -> bool:
    """Ship everything or nothing."""
    if SPEC:
        requires(all(n >= 0 for _, n in order))
    need: dict[str, int] = {}
    for sku, n in order:
        if SPEC:
            invariant(all(v >= 0 for v in need.values()))
        need[sku] = need.get(sku, 0) + n
    if any(inv.available(s) < n for s, n in need.items()):
        return False
    for sku, n in need.items():
        try:
            inv.remove(sku, n)
        except OutOfStock:
            return False
    return True
