# sibon: 2027
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass


def positive(x: int) -> int:
    if x <= 0:
        raise ValueError(x)
    return x


def twice(f: Callable[[int], int], x: int) -> int:
    return f(f(x))


@dataclass
class Scores:
    points: dict[int, int]

    def of(self, name: int) -> int:
        if name not in self.points:
            raise KeyError(name)
        return self.points[name]

    def order(self) -> list[int]:
        return sorted(self.points, key=self.of, reverse=True)


def sorted_by(xs: list[int], order: list[int]) -> tuple[list[int], int]:
    try:
        return sorted(xs, key=positive), max(xs, key=order.index)
    except ValueError:
        return sorted(xs, key=abs), -1


def applied(x: int) -> int:
    try:
        return twice(positive, x)
    except ValueError:
        return 0


def numbers(texts: list[str]) -> list[str]:
    try:
        return sorted(texts, key=int)
    except ValueError:
        return sorted(texts, key=len)


def best(points: dict[int, int], names: list[int]) -> list[int]:
    scores = Scores({k: v for k, v in points.items()})
    try:
        return sorted(names, key=scores.of)
    except KeyError:
        return scores.order()
