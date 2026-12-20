# adder: 2027
"""A state machine as a closed union of records; illegal transitions are declared exceptions."""
from dataclasses import dataclass
from typing import assert_never

from adder import SPEC, ensures, raises, requires


@dataclass(frozen=True, slots=True)
class Draft:
    items: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Paid:
    items: tuple[str, ...]
    paid_cents: int


@dataclass(frozen=True, slots=True)
class Shipped:
    items: tuple[str, ...]
    tracking: str


@dataclass(frozen=True, slots=True)
class Cancelled:
    reason: str


type Order = Draft | Paid | Shipped | Cancelled


class IllegalTransition(Exception):
    pass


def pay(order: Order, cents: int) -> Paid:
    if SPEC:
        requires(cents > 0)
        raises(IllegalTransition, not isinstance(order, Draft) or len(order.items) == 0)
        ensures(lambda r: isinstance(order, Draft) and r.items == order.items and r.paid_cents == cents)
    match order:
        case Draft(items=items) if len(items) > 0:
            return Paid(items, cents)
        case Draft() | Paid() | Shipped() | Cancelled():
            raise IllegalTransition
        case _:
            assert_never(order)


def can_cancel(order: Order) -> bool:
    return isinstance(order, (Draft, Paid))


def cancel(order: Order, reason: str) -> Order:
    """Total: never raises. Orders that cannot be cancelled are returned unchanged."""
    if SPEC:
        ensures(lambda r: isinstance(r, Cancelled) if can_cancel(order) else r == order)
    if can_cancel(order):
        return Cancelled(reason)
    return order
