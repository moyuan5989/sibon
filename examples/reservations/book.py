# sibon: 2027
"""The book: what is on the shelves, what is set aside, and for which orders."""
from __future__ import annotations

from dataclasses import dataclass, field, replace

from reservations.model import Count, Line, Order, State, amount
from sibon import SPEC, clone, done, ensures, ghost, implies, invariant, lemma, mutating, old, raises, requires


class Conflict(Exception):
    """The number belongs to another order."""


class UnknownOrder(Exception):
    pass


class Closed(Exception):
    """The order was cancelled, or has been shipped."""


def set_aside(orders: tuple[Order, ...], sku: str) -> int:
    if SPEC:
        ensures(lambda n: n >= 0)
    return sum(o.holds(sku) for o in orders)


@ghost
def fair(book: Book, lines: tuple[Line, ...], granted: tuple[Count, ...]) -> bool:
    """Whether each line got what it asked for, or all that the lines before it had left."""
    if SPEC:
        requires(len(lines) == len(granted))
    return all(granted[i] == min(lines[i].count, book.available(lines[i].sku) - amount(lines[:i], granted[:i], lines[i].sku))
               for i in range(len(lines)))


@lemma
def nobody_holds(orders: tuple[Order, ...], sku: str) -> None:
    if SPEC:
        requires(all(all(line.sku != sku for line in o.lines) for o in orders))
        ensures(set_aside(orders, sku) == 0)
    if len(orders) > 0:
        nobody_holds(orders[:-1], sku)
        assert orders == orders[:-1] + (orders[-1],)


def less(stock: dict[str, int], order: Order) -> dict[str, int]:
    """What remains without the parts of an order."""
    if SPEC:
        ensures(lambda r: all(n == stock.get(sku, 0) - amount(order.lines, order.granted, sku) for sku, n in r.items()))
        ensures(lambda r: all(sku in r for sku in stock) and all(line.sku in r for line in order.lines))
        ensures(lambda r: all(sku in stock or any(line.sku == sku for line in order.lines) for sku in r))
    rest = clone(stock)
    for line, n in zip(order.lines, order.granted, strict=True):
        if SPEC:
            taken = done(zip(order.lines, order.granted, strict=True))
            invariant(all(m == stock.get(sku, 0) - sum(k for d, k in taken if d.sku == sku) for sku, m in rest.items()))
            invariant(all(sku in stock or any(line.sku == sku for line in order.lines) for sku in rest))
            invariant(all(sku in rest for sku in stock) and all(d.sku in rest for d, _ in taken))
        rest[line.sku] = rest.get(line.sku, 0) - n
    return rest


@dataclass(slots=True)
class Book:
    shelf: dict[str, int] = field(default_factory=dict[str, int])
    held: dict[str, int] = field(default_factory=dict[str, int])
    orders: dict[str, Order] = field(default_factory=dict[str, Order])

    @invariant
    def adds_up(self) -> bool:
        return all(n == set_aside(tuple(self.orders.values()), sku) for sku, n in self.held.items())

    @invariant
    def complete(self) -> bool:
        return all(all(line.sku in self.held for line in o.lines) for o in self.orders.values())

    @invariant
    def never_oversold(self) -> bool:
        return all(0 <= n <= self.shelf.get(sku, 0) for sku, n in self.held.items())

    @invariant
    def never_negative(self) -> bool:
        return all(n >= 0 for n in self.shelf.values())

    def available(self, sku: str) -> int:
        if SPEC:
            ensures(lambda n: n == self.shelf.get(sku, 0) - self.held.get(sku, 0) and n >= 0)
        return self.shelf.get(sku, 0) - self.held.get(sku, 0)

    @mutating
    def receive(self, sku: str, n: int) -> None:
        if SPEC:
            requires(n > 0)
            ensures(self.shelf == old(self.shelf) | {sku: old(self.shelf).get(sku, 0) + n})
            ensures(self.held == old(self.held) and self.orders == old(self.orders))
        self.shelf[sku] = self.shelf.get(sku, 0) + n

    def order(self, name: str) -> Order:
        if SPEC:
            raises(UnknownOrder, name not in self.orders)
            ensures(lambda o: o == self.orders[name])
        if name not in self.orders:
            raise UnknownOrder()
        return self.orders[name]

    @mutating
    def reserve(self, name: str, lines: tuple[Line, ...]) -> Order:
        """Give each line what is still there. A repeated order gets the first answer again."""
        if SPEC:
            raises(Conflict, name in self.orders and self.orders[name].lines != lines, then=self == old(self))
            ensures(lambda o: o.lines == lines and self.orders.get(name) == o)
            ensures(self.shelf == old(self.shelf))
            ensures(implies(name in old(self.orders), self.orders == old(self.orders) and self.held == old(self.held)))
            ensures(lambda o: name in old(self.orders) or o.state == State.HELD and self.orders == old(self.orders) | {name: o})
            ensures(lambda o: name in old(self.orders) or fair(old(self), lines, o.granted))
            ensures(all(sku in self.held for sku in old(self.held)))
            ensures(all(sku in old(self.held) or any(line.sku == sku for line in lines) for sku in self.held))
        if name in self.orders:
            if self.orders[name].lines != lines:
                raise Conflict()
            return self.orders[name]
        held = clone(self.held)
        granted: tuple[Count, ...] = ()
        for line in lines:
            if SPEC:
                invariant(len(granted) == len(done(lines)))
                invariant(all(n <= line.count for line, n in zip(done(lines), granted, strict=True)))
                invariant(all(sku in held for sku in self.held) and all(line.sku in held for line in done(lines)))
                invariant(all(sku in self.held or any(line.sku == sku for line in lines) for sku in held))
                invariant(all(0 <= n <= self.shelf.get(sku, 0) for sku, n in held.items()))
                invariant(all(n == set_aside(tuple(self.orders.values()), sku) + amount(done(lines), granted, sku)
                              for sku, n in held.items()))
                invariant(fair(self, done(lines), granted))
                if line.sku not in self.held:
                    nobody_holds(tuple(self.orders.values()), line.sku)
            n = min(line.count, self.shelf.get(line.sku, 0) - held.get(line.sku, 0))
            held[line.sku] = held.get(line.sku, 0) + n
            granted += (n,)
        order = Order(lines, granted, State.HELD)
        self.held = held
        self.orders[name] = order
        return order

    @mutating
    def cancel(self, name: str) -> None:
        if SPEC:
            raises(UnknownOrder, name not in self.orders, then=self == old(self))
            raises(Closed, name in self.orders and self.orders[name].state == State.SHIPPED, then=self == old(self))
            ensures(self.shelf == old(self.shelf))
            ensures(self.orders == old(self.orders) | {name: replace(old(self.orders)[name], state=State.CANCELLED)})
            ensures(all(sku in self.held for sku in old(self.held)) and all(sku in old(self.held) for sku in self.held))
        order = self.order(name)
        if order.state == State.SHIPPED:
            raise Closed()
        if order.state == State.HELD:
            self.held = less(self.held, order)
            self.orders[name] = replace(order, state=State.CANCELLED)

    @mutating
    def shipped(self, name: str) -> None:
        """The parts of an order have left the shelves."""
        if SPEC:
            requires(name in self.orders and self.orders[name].state == State.HELD)
            ensures(self.orders == old(self.orders) | {name: replace(old(self.orders)[name], state=State.SHIPPED)})
            ensures(all(n == old(self.shelf).get(sku, 0) - old(self.orders)[name].holds(sku) for sku, n in self.shelf.items()))
            ensures(all(sku in self.shelf for sku in old(self.shelf)))
            ensures(all(sku in old(self.shelf) or any(line.sku == sku for line in old(self.orders)[name].lines) for sku in self.shelf))
            ensures(all(sku in self.held for sku in old(self.held)) and all(sku in old(self.held) for sku in self.held))
        order = self.orders[name]
        self.shelf = less(self.shelf, order)
        self.held = less(self.held, order)
        self.orders[name] = replace(order, state=State.SHIPPED)

    @mutating
    def recount(self, sku: str, n: int) -> None:
        """Somebody has counted an article."""
        if SPEC:
            requires(self.held.get(sku, 0) <= n)
            ensures(self.shelf == old(self.shelf) | {sku: n})
            ensures(self.held == old(self.held) and self.orders == old(self.orders))
        self.shelf[sku] = n
