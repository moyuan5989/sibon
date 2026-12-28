# adder: 2027
"""Orders, and how much of the stock they hold."""
from dataclasses import dataclass
from enum import Enum
from typing import Annotated

from annotated_types import Ge, Gt

from adder import SPEC, ensures, invariant, requires

type Count = Annotated[int, Ge(0)]


class State(Enum):
    HELD = "held"
    SHIPPED = "shipped"
    CANCELLED = "cancelled"


@dataclass(frozen=True, slots=True)
class Line:
    sku: str
    count: Annotated[int, Gt(0)]


def amount(lines: tuple[Line, ...], granted: tuple[Count, ...], sku: str) -> int:
    """How much of an article the lines were granted."""
    if SPEC:
        requires(len(lines) == len(granted))
        ensures(lambda n: n >= 0)
        ensures(lambda n: any(line.sku == sku for line in lines) or n == 0)
    return sum(n for line, n in zip(lines, granted, strict=True) if line.sku == sku)


@dataclass(frozen=True, slots=True)
class Order:
    lines: tuple[Line, ...]
    granted: tuple[Count, ...]
    state: State

    @invariant
    def fits(self) -> bool:
        return len(self.granted) == len(self.lines) and all(
            n <= line.count for line, n in zip(self.lines, self.granted, strict=True))

    def holds(self, sku: str) -> int:
        """How much of an article is set aside for the order."""
        if SPEC:
            ensures(lambda n: n >= 0)
        return amount(self.lines, self.granted, sku) if self.state == State.HELD else 0
