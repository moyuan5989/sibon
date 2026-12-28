# sibon: 2027
"""Calls that change an object, as the first thing that a statement evaluates."""
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, implies, mutating, old, raises, requires


@dataclass
class Team:
    members: dict[str, int]
    queue: list[int]
    total: int = 0

    @mutating
    def leave(self, name: str) -> bool:
        if SPEC:
            ensures(lambda r: r == (name in old(self.members)))
            ensures(name not in self.members)
        return self.members.pop(name, None) is not None

    @mutating
    def step(self) -> None:
        if SPEC:
            requires(len(self.queue) > 0)
            ensures(self.total == old(self.total) + old(self.queue)[-1])
            ensures(self.queue == old(self.queue)[:-1])
        self.total += self.queue.pop()

    @mutating
    def move(self, name: str) -> None:
        if SPEC:
            raises(IndexError, len(self.queue) == 0)
            ensures(self.members[name] == old(self.queue)[-1])
        self.members[name] = self.queue.pop()


def drain(xs: Mut[list[str]]) -> str:
    if SPEC:
        requires(len(xs) > 1)
        ensures(lambda r: r == old(xs)[-1] + "!" + old(xs)[-2])
        ensures(len(xs) == len(old(xs)) - 2)
    last = f"{xs.pop()}!"
    p = xs.pop()
    return last + p


def one(xs: Mut[list[int]], ys: Mut[list[int]]) -> int:
    if SPEC:
        requires(len(xs) > 0 and len(ys) > 1)
        ensures(lambda r: r == (len(old(xs)) - 1 if old(xs)[-1] > 0 else 0))
        ensures(implies(old(xs)[-1] > 0, ys == [abs(old(ys)[-1])] + old(ys)[1:-1]))
    if xs.pop() > 0:
        ys[0] = abs(ys.pop())
        return len(xs)
    return 0


def truth(names: Mut[list[str]], d: Mut[dict[str, int]], rows: Mut[list[list[int]]]) -> int:
    if SPEC:
        requires(len(names) > 1 and len(rows) > 2 and len(rows[-1]) > 0)
        ensures(lambda r: implies(old(names)[-1] == "", r == old(rows)[-1][0]))
        ensures(lambda r: implies(old(names)[-1] != "" and old(names)[-2] in old(d) and old(d)[old(names)[-2]] != 0, r == 1))
        ensures(lambda r: r in (1, 2) or r == old(rows)[-1][0])
    if names.pop():
        name = names.pop()
        if d.pop(name, 0):
            return 1
        return 2 if d.pop(name, 1) == 1 and name not in d else 3
    return rows.pop()[0]


def kinds(xs: Mut[list[int]]) -> str:
    if SPEC:
        requires(len(xs) > 1)
        ensures(lambda r: r == ("zero" if old(xs)[-1] == 0 else str(len(old(xs)) - 1)[:3]))
    match xs.pop():
        case 0:
            return "zero"
        case _:
            return "zero" if len(xs) == 0 else str(len(xs))[:3]
