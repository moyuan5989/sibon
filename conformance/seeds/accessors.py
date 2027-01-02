# sibon: 2027
from __future__ import annotations

from dataclasses import dataclass

from sibon import Mut, mutating


@dataclass
class Board:
    rows: dict[int, list[int]]
    names: dict[tuple[int, int], list[str]]
    grid: list[list[int]]

    def _row(self, n: int) -> list[int]:
        return self.rows[n]

    def _some(self, n: int) -> list[int]:
        return self.rows.get(n, [])

    def _names(self, a: int, b: int) -> list[str]:
        return self.names[a, b + 1]

    @property
    def _last(self) -> list[int]:
        return self.grid[-1]

    @mutating
    def add(self, n: int, x: int) -> int:
        row = self._row(n)
        row.append(x)
        self._row(n).append(len(self._some(n + 1)))
        self._last[0] += x
        return sum(self._row(n)) + len(row)

    @mutating
    def rename(self, a: int, name: str) -> list[str]:
        try:
            names = self._names(b=a, a=a)
            names.append(name)
        except KeyError:
            return []
        return [n for n in self._names(a, a)]


@dataclass
class Wide(Board):
    extra: int

    def width(self, n: int) -> int:
        return len(self._some(n)) + max(len(self._some(k)) for k in range(n, n + 3)) + self.extra


def _line(grid: list[list[int]], i: int) -> list[int]:
    return grid[i]


def move(grid: Mut[list[list[int]]], i: int, j: int) -> int:
    line = _line(grid, i)
    line.append(j)
    x = _line(grid, j).pop()
    return x + len(_line(grid, i))


def board(n: int, x: int) -> tuple[int, list[str], int, list[list[int]]]:
    found = Wide({0: [1], 1: [2, 3]}, {(0, 1): ["a"]}, [[0]], 5)
    added = found.add(n, x)
    names = found.rename(n, "b")
    return added, names, found.width(n), [row.copy() for row in found.grid]
