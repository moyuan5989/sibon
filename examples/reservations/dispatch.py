# adder: 2027
"""Sending orders out. The warehouse is a service that is sometimes not there."""
from typing import Protocol

from adder import SPEC, Capability, Mut, calls, done, ensures, implies, invariant, mutating, old, raises, requires
from reservations.book import Book, Closed, UnknownOrder
from reservations.model import Order, State, amount


class Unavailable(Exception):
    pass


class Warehouse(Capability, Protocol):
    @mutating
    def dispatch(self, order: str, parts: tuple[tuple[str, int], ...]) -> None:
        """Send the parts of an order. The host makes sure that a repeated number is not sent twice."""
        if SPEC:
            requires(all(n > 0 for _, n in parts))
            raises(Unavailable)
        raise NotImplementedError


def packing(order: Order) -> tuple[tuple[str, int], ...]:
    """What the warehouse has to send: the lines that got something."""
    if SPEC:
        ensures(lambda parts: all(n > 0 for _, n in parts))
        ensures(lambda parts: all(sum(n for sku, n in parts if sku == line.sku) == amount(order.lines, order.granted, line.sku)
                                  for line in order.lines))
    parts: tuple[tuple[str, int], ...] = ()
    for line, n in zip(order.lines, order.granted, strict=True):
        if SPEC:
            invariant(all(k > 0 for _, k in parts))
            invariant(all(sum(k for sku, k in parts if sku == d.sku)
                          == sum(k for e, k in done(zip(order.lines, order.granted, strict=True)) if e.sku == d.sku)
                          for d in order.lines))
        if n > 0:
            parts += ((line.sku, n),)
    return parts


def ship(book: Mut[Book], warehouse: Mut[Warehouse], name: str, attempts: int) -> bool:
    """Whether the order is on its way. If the warehouse does not answer, the order stays reserved."""
    if SPEC:
        raises(UnknownOrder, name not in book.orders, then=book == old(book) and len(calls(warehouse.dispatch)) == 0)
        raises(Closed, name in book.orders and book.orders[name].state == State.CANCELLED,
               then=book == old(book) and len(calls(warehouse.dispatch)) == 0)
        ensures(lambda sent: sent == (book.orders[name].state == State.SHIPPED))
        ensures(lambda sent: sent or book == old(book))
        ensures(implies(old(book).orders[name].state == State.SHIPPED, book == old(book)))
        ensures(all(o == old(book).orders[k] for k, o in book.orders.items() if k != name))
        ensures(len(calls(warehouse.dispatch)) <= max(0, attempts))
        ensures(all(c.args == (name, packing(old(book).orders[name])) for c in calls(warehouse.dispatch)))
        ensures(lambda sent: sent == (old(book).orders[name].state == State.SHIPPED or any(c.ok for c in calls(warehouse.dispatch))))
    order = book.order(name)
    match order.state:
        case State.CANCELLED:
            raise Closed()
        case State.SHIPPED:
            return True
        case State.HELD:
            pass
    parts = packing(order)
    for _ in range(attempts):
        if SPEC:
            invariant(book == old(book))
            invariant(len(calls(warehouse.dispatch)) == len(done(range(attempts))))
            invariant(all(not c.ok and c.args == (name, parts) for c in calls(warehouse.dispatch)))
        try:
            warehouse.dispatch(name, parts)
        except Unavailable:
            continue
        book.shipped(name)
        return True
    return False
