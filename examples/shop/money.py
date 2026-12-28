# sibon: 2027
"""Amounts of money are whole cents."""
from typing import Annotated

from annotated_types import Ge, Le

from sibon import SPEC, ensures

type Cents = Annotated[int, Ge(0)]
type Percent = Annotated[int, Ge(0), Le(100)]


def share(amount: Cents, percent: Percent) -> Cents:
    """A percentage of an amount, rounded down."""
    if SPEC:
        ensures(lambda r: 100 * r <= amount * percent < 100 * (r + 1))
        ensures(lambda r: r <= amount and (percent < 100 or r == amount))
    return amount * percent // 100
