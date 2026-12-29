# sibon: 2027
"""Sums and numbers of elements after one of them has changed or gone."""
from dataclasses import dataclass, replace

from sibon import SPEC, Mut, ensures, invariant, mutating, old, requires


@dataclass(frozen=True)
class Item:
    owner: str
    cents: int


def cut(xs: list[int], i: int) -> list[int]:
    if SPEC:
        requires(0 <= i < len(xs))
        ensures(lambda r: sum(r) == sum(xs) - xs[i])
    return xs[:i] + xs[i + 1:]


def pop_one(xs: Mut[list[Item]], i: int, who: str) -> Item:
    if SPEC:
        requires(0 <= i < len(xs))
        ensures(lambda r: sum(x.cents for x in xs) == sum(x.cents for x in old(xs)) - r.cents)
        ensures(lambda r: len([x for x in xs if x.owner == who]) == len([x for x in old(xs) if x.owner == who]) - int(r.owner == who))
    return xs.pop(i)


def hand_over(xs: Mut[list[Item]], i: int, who: str) -> None:
    if SPEC:
        requires(0 <= i < len(xs) and xs[i].owner != who)
        ensures(sum(1 for x in xs if x.owner == who) == sum(1 for x in old(xs) if x.owner == who) + 1)
    xs[i] = replace(xs[i], owner=who)


class Book:
    def __init__(self) -> None:
        self.items: dict[str, Item] = {}
        self.total: int = 0

    @invariant
    def adds_up(self) -> bool:
        return self.total == sum(i.cents for i in self.items.values())

    def of(self, who: str) -> int:
        return sum(i.cents for i in self.items.values() if i.owner == who)

    @mutating
    def put(self, key: str, who: str, cents: int) -> None:
        if key in self.items:
            raise ValueError(key)
        self.items[key] = Item(who, cents)
        self.total += cents

    @mutating
    def drop(self, key: str) -> None:
        if key not in self.items:
            raise KeyError(key)
        self.total -= self.items[key].cents
        del self.items[key]

    @mutating
    def change(self, key: str, cents: int) -> None:
        if key not in self.items:
            raise KeyError(key)
        before = self.items[key]
        self.items[key] = replace(before, cents=cents)
        self.total += cents - before.cents


def dropping(book: Mut[Book], key: str, who: str) -> None:
    before, total = book.of(who), book.total
    gone = book.items.get(key, Item("", 0))
    book.drop(key)
    assert book.total == total - gone.cents
    assert book.of(who) == before - (gone.cents if gone.owner == who else 0)


def moving(book: Mut[Book], a: str, b: str, cents: int) -> None:
    if a in book.items and b in book.items and a != b:
        total = book.total
        book.change(a, book.items[a].cents - cents)
        book.change(b, book.items[b].cents + cents)
        assert book.total == total


def two(book: Mut[Book], a: str, b: str, who: str) -> None:
    before = book.of(who)
    book.put(a, who, 1)
    book.put(b, who, 2)
    assert book.of(who) == before + 3 and a != b
