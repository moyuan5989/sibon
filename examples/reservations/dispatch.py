# sibon: 2027
"""Sending orders out. The warehouse is a service that is sometimes not there."""
from typing import Protocol

from reservations.book import Book, Closed, UnknownOrder, less
from reservations.model import Order, State, amount
from sibon import SPEC, Capability, Mut, calls, done, ensures, implies, invariant, mutating, old, raises, requires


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
        ensures(lambda parts: all(any(line.sku == sku for line in order.lines) for sku, _ in parts))
    parts: tuple[tuple[str, int], ...] = ()
    for line, n in zip(order.lines, order.granted, strict=True):
        if SPEC:
            packed = done(zip(order.lines, order.granted, strict=True))
            invariant(all(k > 0 for _, k in parts))
            invariant(all(any(d.sku == sku for d in order.lines) for sku, _ in parts))
            invariant(all(sum(k for sku, k in parts if sku == d.sku) == sum(k for e, k in packed if e.sku == d.sku) for d in order.lines))
        if n > 0:
            parts += ((line.sku, n),)
    return parts


def ship(book: Mut[Book], warehouse: Mut[Warehouse], name: str, attempts: int) -> bool:
    """Whether the order is on its way. If the warehouse does not answer, the order stays reserved."""
    if SPEC:
        sent = calls(warehouse.dispatch)
        order_before = old(book).orders[name]
        raises(UnknownOrder, name not in book.orders, then=book == old(book) and len(sent) == 0)
        raises(Closed, name in book.orders and book.orders[name].state == State.CANCELLED,
               then=book == old(book) and len(sent) == 0)
        ensures(lambda gone: gone == (book.orders[name].state == State.SHIPPED))
        ensures(lambda gone: gone or book == old(book))
        ensures(lambda gone: implies(gone and order_before.state == State.HELD,
                                     book.shelf == less(old(book).shelf, order_before) and book.held == less(old(book).held, order_before)))
        ensures(implies(order_before.state == State.SHIPPED, book == old(book) and len(sent) == 0))
        ensures(all(o == old(book).orders[k] for k, o in book.orders.items() if k != name))
        ensures(len(sent) <= max(0, attempts))
        ensures(lambda gone: gone or len(sent) == max(0, attempts))
        ensures(all(not c.ok for c in sent[:-1]))
        ensures(all(c.args == (name, packing(order_before)) for c in sent))
        ensures(lambda gone: gone == (order_before.state == State.SHIPPED or any(c.ok for c in sent)))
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
            failed = calls(warehouse.dispatch)
            invariant(book == old(book))
            invariant(len(failed) == len(done(range(attempts))))
            invariant(all(not c.ok and c.args == (name, parts) for c in failed))
        try:
            warehouse.dispatch(name, parts)
        except Unavailable:
            continue
        book.shipped(name)
        return True
    return False
