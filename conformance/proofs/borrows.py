# sibon: 2027
"""Places that are reached in two ways: views, indices that change, and values that are handed over by a call that raises."""
from collections.abc import Callable
from dataclasses import dataclass
from typing import Annotated, Literal

from annotated_types import Ge

from sibon import SPEC, Mut, Own, ensures, old, raises, requires
from sibon.aio import gather


@dataclass(slots=True)
class Cursor:
    at: int


@dataclass(eq=False)
class Low(Exception):
    level: Annotated[int, Ge(1)]


def fill(xs: Mut[list[int]], ys: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == len(ys) and len(xs) == len(old(xs)) + 1)
    xs.append(1)
    return len(ys)


def ask(xs: Mut[list[int]], test: Callable[[int], int]) -> int:
    if SPEC:
        ensures(lambda r: r == test(9) and xs == old(xs) + [9])
    xs.append(9)
    return test(9)


def fill_two(grid: Mut[list[list[int]]], i: int, j: int) -> int:
    if SPEC:
        requires(0 <= i < len(grid) and 0 <= j < len(grid) and i != j)
        ensures(lambda r: r == len(old(grid)[j]))
    row = grid[j]
    n = len(row)
    m = fill(grid[i], grid[j])
    assert m == n
    return m


def ask_two(grid: Mut[list[list[int]]], i: int, j: int) -> int:
    if SPEC:
        requires(0 <= i < len(grid) and 0 <= j < len(grid) and i != j)
        ensures(lambda r: r == old(grid)[j].count(9))
    row = grid[j]
    n = row.count(9)
    m = ask(grid[i], grid[j].count)
    return m if m == n else n


def ask_pair(i: int) -> int:
    if SPEC:
        requires(0 < i < 3)
        ensures(lambda r: r == 0)
    rows = ([1], [2], [3])
    return ask(rows[0], rows[i].count)


def advance(cursor: Mut[Cursor], xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures(cursor.at == old(cursor.at) + 1 and len(xs) == 0)
    cursor.at += 1
    xs.clear()


def clear_at(cursor: Mut[Cursor], grid: Mut[list[list[int]]]) -> int:
    if SPEC:
        requires(0 <= cursor.at < len(grid))
        ensures(lambda r: r == 0 and cursor.at == old(cursor.at) + 1)
    i = cursor.at
    advance(cursor, grid[cursor.at])
    return len(grid[i])


def renew(xs: Own[list[int]], n: int) -> list[int]:
    if SPEC:
        raises(Low, n < 1, then=lambda e: e.level == 1)
        ensures(lambda r: len(r) == len(old(xs)) + 1)
    xs.append(n)
    if n < 1:
        raise Low(1)
    return xs


def renewed(n: int) -> int:
    if SPEC:
        ensures(lambda r: r == (1 if n < 1 else 2))
    xs = [0]
    size = len(xs)
    try:
        xs = renew(xs, n)
        return len(xs)
    except Low as error:
        return size if error.level == 1 else 0


def last_choice(n: int) -> int:
    if SPEC:
        ensures(lambda r: r >= 1)
    pair = (1, 2)
    row: tuple[Literal[1, 2], ...] = pair
    for _ in range(n):
        row = pair
    return row[1] if len(row) > 1 else 1


async def clear(xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures(len(xs) == 0)
    xs.clear()


async def step(cursor: Mut[Cursor]) -> int:
    if SPEC:
        raises(Low, cursor.at > 5)
        ensures(lambda r: r == cursor.at and cursor.at == old(cursor.at) + 1)
    if cursor.at > 5:
        raise Low(cursor.at)
    cursor.at += 1
    return cursor.at


async def step_and_clear(cursor: Mut[Cursor], grid: Mut[list[list[int]]]) -> int:
    if SPEC:
        requires(0 <= cursor.at < len(grid))
        ensures(lambda r: r == 0)
    i = cursor.at
    try:
        await gather(step(cursor), clear(grid[cursor.at]))
    except Low:
        return len(grid[i])
    return len(grid[i])
