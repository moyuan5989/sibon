# sibon: 2027
"""Loops that change only elements of a collection: the keys of a dictionary stay, and so does the length of a list."""
from sibon import SPEC, Mut, ensures, mutating, old, requires


class Queues:
    def __init__(self) -> None:
        self.waiting: dict[str, list[int]] = {}
        self.served: dict[str, int] = {}

    @mutating
    def enter(self, name: str, n: int) -> None:
        if name not in self.waiting:
            self.waiting[name] = []
        self.waiting[name].append(n)

    @mutating
    def serve(self, name: str, most: int) -> int:
        if name not in self.waiting:
            raise KeyError(name)
        served = 0
        for _ in range(most):
            if len(self.waiting[name]) == 0:
                break
            self.waiting[name].pop(0)
            self.served[name] = self.served.get(name, 0) + 1
            served += 1
        return served

    @mutating
    def leave(self, name: str) -> None:
        if name in self.waiting:
            del self.waiting[name]


def add_all(stock: Mut[dict[str, int]], more: list[tuple[str, int]], first: str) -> int:
    if SPEC:
        requires(first in stock)
        ensures(all(k in stock for k in old(stock)))
    for name, n in more:
        if name in stock:
            stock[name] += n
        else:
            stock[name] = n
    return stock[first]


def clear(xs: Mut[list[int]], i: int) -> int:
    if SPEC:
        requires(0 <= i < len(xs))
        ensures(len(xs) == len(old(xs)))
    for j in range(len(xs)):
        if j % 2 == 0:
            xs[j] = 0
    return xs[i]


def rows_cleared(rows: Mut[list[list[int]]]) -> int:
    if SPEC:
        requires(len(rows) > 0)
    for i in range(len(rows)):
        rows[i].append(0)
        rows[i] = rows[i] + [1]
    return len(rows[0])


def move(stock: Mut[dict[str, int]], a: str, b: str, times: int) -> int:
    if a not in stock or b not in stock:
        return 0
    for _ in range(times):
        stock[a], stock[b] = stock[b], stock[a]
    return stock[a] - stock[b]
