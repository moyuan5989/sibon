# sibon: 2027
"""Rules about several operations. Callers know what the operations do from their bodies."""
from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, invariant, mutating, raises


class Short(Exception):
    pass


@dataclass
class Line:
    sku: str
    units: int


class Store:
    def __init__(self, site: str) -> None:
        if site == "":
            raise ValueError("site")
        self.site: str = site
        self.free: dict[str, int] = {}
        self.lines: dict[str, Line] = {}
        self.shipped: int = 0

    @invariant
    def positive(self) -> bool:
        return all(n > 0 for n in self.free.values())

    def available(self, sku: str) -> int:
        return self.free.get(sku, 0)

    @mutating
    def receive(self, sku: str, units: int) -> int:
        if units <= 0:
            raise ValueError("units")
        self.free[sku] = self.free.get(sku, 0) + units
        return self.free[sku]

    @mutating
    def reserve(self, order: str, sku: str, units: int) -> None:
        if order in self.lines:
            raise KeyError(order)
        if units <= 0 or self.available(sku) < units:
            raise Short()
        self._take(sku, units)
        self.lines[order] = Line(sku, units)

    @mutating
    def _take(self, sku: str, units: int) -> None:
        left = self.available(sku) - units
        if left < 0 or units <= 0:
            raise Short()
        if left == 0:
            self.free.pop(sku, None)
        else:
            self.free[sku] = left

    @mutating
    def cancel(self, order: str) -> bool:
        line = self.lines.pop(order, None)
        if line is None:
            return False
        if line.units > 0:
            self.free[line.sku] = self.free.get(line.sku, 0) + line.units
        return True

    @mutating
    def ship(self, order: str) -> None:
        try:
            if order not in self.lines:
                raise KeyError(order)
            self.lines.pop(order, None)
        except KeyError:
            self.shipped -= 1
        finally:
            self.shipped += 1


def reserving_takes_units(store: Mut[Store], order: str, sku: str, units: int) -> None:
    before = store.available(sku)
    store.reserve(order, sku, units)
    assert store.available(sku) == before - units and units > 0
    assert store.lines[order] == Line(sku, units)


def cancelling_undoes_a_reservation(store: Mut[Store], order: str, sku: str, units: int) -> None:
    before = store.available(sku)
    store.reserve(order, sku, units)
    done = store.cancel(order)
    assert done and store.available(sku) == before and order not in store.lines


def other_goods_stay(store: Mut[Store], order: str, sku: str, other: str, units: int) -> None:
    before = store.available(other)
    try:
        store.reserve(order, sku, units)
    except Short:
        assert units <= 0 or store.available(sku) < units
    assert other == sku or store.available(other) == before


def shipping_counts_known_orders(store: Mut[Store], order: str) -> None:
    known, before = order in store.lines, store.shipped
    store.ship(order)
    assert store.shipped == before + int(known)


def receiving_is_refused_only_for_no_units(store: Mut[Store], sku: str, units: int) -> int:
    if SPEC:
        raises(ValueError, units <= 0)
    before = store.available(sku)
    now = store.receive(sku, units)
    assert now == before + units == store.available(sku)
    return now


def example() -> None:
    store = Store("north")
    total = store.receive("bolt", 3)
    store.reserve("a", "bolt", 3)
    assert total == 3 and store.available("bolt") == 0
    again = store.cancel("a")
    assert again and store.available("bolt") == 3


def members(groups: dict[int, int], group: int) -> list[int]:
    return sorted([k for k, g in groups.items() if g == group])


def has_above(groups: dict[int, int], group: int, limit: int) -> bool:
    return any(k > limit for k in members(groups, group))


def is_above(groups: dict[int, int], group: int, limit: int, i: int) -> bool:
    if SPEC:
        raises(IndexError, i < 0)
        ensures(lambda r: not r or has_above(groups, group, limit))
    if i < 0:
        raise IndexError(i)
    rows = sorted([k for k, g in groups.items() if g == group])
    return i < len(rows) and rows[i] > limit
