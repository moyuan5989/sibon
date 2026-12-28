# sibon: 2027
"""A module that uses the contracts of another one."""
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge

from shop.money import Cents, Percent, share
from sibon import SPEC, done, ensures, invariant


@dataclass(frozen=True, slots=True)
class Item:
    price: Cents
    count: Annotated[int, Ge(1)]


def total(items: tuple[Item, ...]) -> Cents:
    if SPEC:
        ensures(lambda r: r == sum(i.price * i.count for i in items))
    result = 0
    for item in items:
        if SPEC:
            invariant(result >= 0 and result == sum(i.price * i.count for i in done(items)))
        result += item.price * item.count
    return result


def to_pay(items: tuple[Item, ...], discount: Percent) -> Cents:
    if SPEC:
        ensures(lambda r: r == total(items) - share(total(items), discount))
        ensures(lambda r: r <= total(items) and (discount < 100 or r == 0))
    price = total(items)
    return price - share(price, discount)
