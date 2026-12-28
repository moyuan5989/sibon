# sibon: 2027
"""Pure business logic: money as integer cents, records as frozen dataclasses."""
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge, Le

from sibon import SPEC, ensures

type Cents = Annotated[int, Ge(0)]
type Percent = Annotated[int, Ge(0), Le(100)]
type BasisPoints = Annotated[int, Ge(0), Le(10_000)]


@dataclass(frozen=True, slots=True)
class Line:
    sku: str
    unit_price: Cents
    quantity: Annotated[int, Ge(1)]


@dataclass(frozen=True, slots=True)
class Invoice:
    subtotal: Cents
    discount: Cents
    tax: Cents
    total: Cents


def subtotal(lines: tuple[Line, ...]) -> int:
    return sum(line.unit_price * line.quantity for line in lines)


def price(lines: tuple[Line, ...], discount: Percent, tax: BasisPoints) -> Invoice:
    if SPEC:
        ensures(lambda r: r.subtotal == subtotal(lines))
        ensures(lambda r: r.discount <= r.subtotal)
        ensures(lambda r: r.total == r.subtotal - r.discount + r.tax)
        ensures(lambda r: implies_no_tax(tax, r))
    gross = subtotal(lines)
    off = gross * discount // 100
    taxable = gross - off
    levy = (taxable * tax + 5_000) // 10_000          # round half up
    return Invoice(subtotal=gross, discount=off, tax=levy, total=taxable + levy)


def implies_no_tax(tax: BasisPoints, invoice: Invoice) -> bool:
    return tax != 0 or invoice.tax == 0
