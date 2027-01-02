# sibon: 2027
"""Changes through a name for a part of an object, and through the variable of a loop. Every function is proved."""
from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field

from sibon import SPEC, Mut, done, ensures, invariant, mutating, old, requires


def add(rows: Mut[dict[str, list[int]]], key: str, n: int) -> None:
    if SPEC:
        ensures(rows[key] == (old(rows)[key] if key in old(rows) else []) + [n])
        ensures(all(rows[k] == old(rows)[k] for k in old(rows) if k != key))
    row = rows.setdefault(key, [])
    row.append(n)


def two_rows(grid: Mut[list[list[int]]], i: int, j: int) -> None:
    if SPEC:
        requires(0 <= i < len(grid) and 0 <= j < len(grid) and i != j)
        ensures(grid[i] == old(grid)[i] + [1] and grid[j] == old(grid)[j] + [2])
    first = grid[i]
    second = grid[j]
    first.append(1)
    second.append(2)
    assert first[-1] + second[-1] == 3


def same_row(grid: Mut[list[list[int]]]) -> int:
    """Both names refer to the row that was changed."""
    if SPEC:
        requires(len(grid) > 0)
        ensures(lambda r: r == len(old(grid)[0]) + 2)
    row = grid[0]
    again = grid[0]
    row.append(1)
    again.append(2)
    return len(row)


def moved_on(rows: Mut[dict[int, list[int]]], key: int) -> None:
    """The name stands for the row at the key that `key` was."""
    if SPEC:
        requires(key in rows)
        ensures(rows[key] == old(rows)[key] + [7])
    row = rows[key]
    key += 1
    row.append(7)


def fill(rooms: Mut[dict[int, list[int]]], room: int, n: int) -> None:
    if SPEC:
        requires(room in rooms and n >= 0)
        ensures(len(rooms[room]) == len(old(rooms)[room]) + n)
        ensures(all(rooms[k] == old(rooms)[k] for k in rooms if k != room))
    row = rooms[room]
    for i in range(n):
        if SPEC:
            invariant(len(row) == len(old(rooms)[room]) + i)
        row.append(i)


def drain(rooms: Mut[dict[str, list[int]]], room: str) -> None:
    if SPEC:
        requires(room in rooms)
        ensures(rooms[room] == [])
        ensures(all(rooms[k] == old(rooms)[k] for k in rooms if k != room))
    row = rooms[room]
    while row:
        row.pop()


@dataclass
class Item:
    price: int
    paid: bool = False
    tags: list[str] = field(default_factory=list[str])


def pay(items: Mut[list[Item]]) -> None:
    if SPEC:
        ensures(len(items) == len(old(items)) and all(item.paid for item in items))
        ensures(all(items[i].price == old(items)[i].price for i in range(len(items))))
    for item in items:
        item.paid = True


def discount(items: Mut[list[Item]], limit: int) -> None:
    """What a round does can depend on its element."""
    if SPEC:
        ensures(all(items[i].price == min(old(items)[i].price, limit) for i in range(len(old(items)))))
    for item in items:
        if item.price > limit:
            item.price = limit


def number(grid: Mut[list[list[int]]]) -> None:
    if SPEC:
        ensures(len(grid) == len(old(grid)) and all(grid[i] == old(grid)[i] + [i] for i in range(len(grid))))
    for i, row in enumerate(grid):
        row.append(i)


def each_of_each(planes: Mut[list[list[list[int]]]]) -> None:
    if SPEC:
        ensures(len(planes) == len(old(planes)) and all(len(planes[i]) == len(old(planes)[i]) for i in range(len(planes))))
        ensures(all(planes[i][j] == old(planes)[i][j] + [1] for i in range(len(planes)) for j in range(len(planes[i]))))
    for plane in planes:
        for row in plane:
            row.append(1)


def raise_all(prices: Mut[dict[str, Item]], n: int) -> None:
    if SPEC:
        ensures(list(prices) == list(old(prices)))
        ensures(all(prices[k].price == old(prices)[k].price + n for k in prices))
    for item in prices.values():
        item.price += n


def tag_all(items: Mut[dict[int, Item]], tag: str) -> None:
    if SPEC:
        ensures(all(items[k].tags == old(items)[k].tags + [tag] for k in items))
    for _, item in items.items():
        tags = item.tags
        tags.append(tag)


def collect(items: Mut[list[Item]]) -> int:
    """`done(items)` are the elements so far as they are now."""
    if SPEC:
        ensures(lambda r: r == sum(item.price for item in items))
    total = 0
    for item in items:
        if SPEC:
            invariant(total == sum(i.price for i in done(items)))
        total += item.price
        item.paid = True
    return total


def up_to(items: Mut[list[Item]], limit: int) -> None:
    """The elements that the loop does not reach are left alone."""
    if SPEC:
        ensures(len(items) == len(old(items)))
        ensures(all(items[i].paid == (old(items)[i].paid or i <= limit) for i in range(len(items)) if limit >= 0))
    for i, item in enumerate(items):
        if SPEC:
            invariant(limit < 0 or i <= limit + 1)
        if i > limit:
            break
        item.paid = True


def total(items: Sequence[Item]) -> int:
    return sum(item.price for item in items)


@dataclass
class Order:
    items: list[Item]
    notes: dict[str, list[str]]

    @mutating
    def pay(self) -> None:
        if SPEC:
            ensures(all(item.paid for item in self.items) and total(self.items) == total(old(self).items))
            ensures(self.notes == old(self).notes)
        for item in self.items:
            item.paid = True

    @mutating
    def note(self, key: str, text: str) -> None:
        if SPEC:
            ensures(self.notes[key][-1] == text and self.items == old(self).items)
        notes = self.notes.setdefault(key, [])
        notes.append(text)
