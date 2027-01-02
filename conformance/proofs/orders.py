# sibon: 2027
"""Lists that are sorted in two steps, and sorted rows with the same order. Every function is proved."""
from __future__ import annotations

from sibon import SPEC, ensures, requires


def by_weight(weights: dict[str, int]) -> list[str]:
    """The heaviest first, and equal ones by name."""
    if SPEC:
        ensures(lambda r: r == [name for _, name in sorted([(-weight, name) for name, weight in weights.items()])])
    return sorted(sorted(weights), key=lambda name: weights[name], reverse=True)


def lightest_first(weights: dict[int, int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == [n for _, _, n in sorted([(weight, 0, n) for n, weight in weights.items()])])
    return sorted(sorted(weights), key=lambda n: weights[n])


def first_come(weights: dict[int, int], ticks: dict[int, int]) -> list[int]:
    """Equal ones in the order in which they came."""
    if SPEC:
        requires(all(n in ticks for n in weights))
        requires(all(ticks[list(weights)[i]] < ticks[list(weights)[j]] for i in range(len(weights)) for j in range(i + 1, len(weights))))
        ensures(lambda r: r == [n for _, _, n in sorted([(-weights[n], ticks[n], n) for n in weights])])
    return sorted(list(weights), key=lambda n: weights[n], reverse=True)


def same_last_digit(xs: list[int], i: int, j: int) -> bool:
    if SPEC:
        requires(0 <= i < j < len(xs))
        ensures(lambda r: r)
    ys = sorted(sorted(xs), key=lambda x: x % 10)
    return ys[i] % 10 < ys[j] % 10 or ys[i] <= ys[j]


def heavier(weights: dict[int, int], limit: int) -> int:
    if SPEC:
        ensures(lambda r: r == len([n for n in weights if weights[n] > limit]))
    return len([n for n in sorted(sorted(weights), key=lambda n: weights[n], reverse=True) if weights[n] > limit])


class Scale:
    def __init__(self) -> None:
        self.weights: dict[int, int] = {}

    def weight(self, name: int) -> int:
        if name not in self.weights:
            raise KeyError(name)
        return self.weights[name]

    def heavier(self, limit: int) -> int:
        """`self.weight(name)` is the same as `self.weights[name]`."""
        if SPEC:
            ensures(lambda r: r == len([n for n, weight in self.weights.items() if weight > limit]))
        return len([n for n in sorted(self.weights) if self.weight(n) > limit])
