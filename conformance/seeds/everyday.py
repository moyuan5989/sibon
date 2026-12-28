# sibon: 2027
"""Bit operations, ranges with a step, nested comprehensions, sorting by a key, and recursion on a tree."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Folder:
    name: str
    size: int
    children: tuple[Folder, ...]


def masked(mode: int, n: int) -> int:
    return mode & 6 | n ^ ~mode


def shifted(a: int, n: int) -> int:
    return (a << n % 5) + (a >> n % 5) if n >= 0 else a


def toggled(flags: int, n: int) -> int:
    flags ^= 1 << n % 4
    flags |= 8
    flags &= ~1
    return flags


def stepped(n: int, step: int) -> list[int]:
    return [i for i in range(n, 0, step if step != 0 else 1)]


def pairs(rows: list[list[int]], ys: list[int]) -> list[tuple[int, int]]:
    return [(x, y) for row in rows for x in row if x > 0 for y in ys]


def positions(rows: list[list[int]]) -> dict[int, int]:
    return {x: i for i, row in enumerate(rows) for x in row}


def merged(xs: list[int], ys: list[int]) -> int:
    n = min(len(xs), len(ys))
    return sum(i * x - y for i, x, y in zip(range(n), xs[:n], ys[:n], strict=True))


def total(f: Folder) -> int:
    return f.size + sum(total(c) for c in f.children)


def largest_first(fs: list[Folder]) -> list[str]:
    return [f.name for f in sorted(fs, key=lambda f: (-f.size, f.name))]


def chosen(xs: list[int], rank: Callable[[int], int]) -> int:
    return max(xs, key=rank, default=0) - min(xs, key=lambda x: (rank(x), x), default=0)


def fields(row: str) -> list[str]:
    return [part.strip().replace("a", "") for part in row.split(",") if part.count("0") < 2]
