# sibon: 2027
"""Loops that break an invariant of their object for a while. Every function is proved."""
from __future__ import annotations

from sibon import SPEC, decreases, ensures, invariant, mutating, old, raises


class Basket:
    def __init__(self) -> None:
        self.weights: list[int] = []
        self.total = 0
        self.changes = 0
        self.largest = 0

    @invariant
    def added(self) -> bool:
        return self.total == sum(self.weights)

    @invariant
    def bounded(self) -> bool:
        return all(w <= self.largest for w in self.weights)

    @invariant
    def counted(self) -> bool:
        return self.changes >= 0

    @mutating
    def put(self, weight: int) -> None:
        if SPEC:
            ensures(self.weights == old(self).weights + [weight])
        self.weights.append(weight)
        self.total += weight
        self.largest = max(self.largest, weight)

    def share(self, parts: int) -> int:
        """`changes` is not negative, and the loops below have to know it."""
        if SPEC:
            raises(ValueError, parts < 0)
        if parts < 0:
            raise ValueError(parts)
        return self.total // (parts + self.changes + 1)

    @mutating
    def halve(self) -> None:
        """`total` is wrong until the loop has ended."""
        for i in range(len(self.weights)):
            self.weights[i] = min(self.weights[i] // 2, self.largest)
            self.changes += 1
        self.total = sum(self.weights)

    @mutating
    def clear_until(self, limit: int) -> int:
        while self.weights and self.weights[-1] > limit:
            if SPEC:
                decreases(len(self.weights))
            self.weights.pop()
            self.changes += 1
        self.total = sum(self.weights)
        return 100 // (self.changes + 1)

    @mutating
    def replace_first(self, before: int, after: int) -> bool:
        """It restores the object also where it leaves the loop."""
        for i in range(len(self.weights)):
            if self.weights[i] == before:
                self.weights[i] = after
                self.total = sum(self.weights)
                self.largest = max(self.largest, after)
                return True
            self.changes += 1
        return False

    @mutating
    def repeat(self, times: int) -> int:
        """One loop inside another: both do without `added`."""
        done = 0
        for _ in range(times):
            for i in range(len(self.weights)):
                self.weights[i] -= 1
                self.changes += 1
            done += 100 // (self.changes + 1)
        self._add_up()
        return done

    @mutating
    def _add_up(self) -> None:
        self.total = sum(self.weights)

    @mutating
    def _scale(self, factor: int) -> None:
        """Only `scale` calls it, which restores the object."""
        for i in range(len(self.weights)):
            self.weights[i] *= factor

    @mutating
    def scale(self, factor: int) -> None:
        self._scale(factor)
        self._add_up()
        self.largest = max([0, *self.weights])
