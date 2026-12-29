# sibon: 2027
"""`defaultdict`: reading a missing key adds it."""
from __future__ import annotations

from collections import defaultdict

from sibon import SPEC, Mut, ensures, invariant, mutating, old, requires


def count(words: list[str]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: all(w in r for w in words))
    counts: defaultdict[str, int] = defaultdict(int)
    for w in words:
        counts[w] += 1
    return dict(counts)


def group(words: list[str]) -> dict[int, list[str]]:
    if SPEC:
        ensures(lambda r: all(len(w) in r for w in words))
    groups: defaultdict[int, list[str]] = defaultdict(list)
    for w in words:
        groups[len(w)].append(w)
    return dict(groups)


def read(d: Mut[defaultdict[str, int]], k: str) -> int:
    if SPEC:
        ensures(lambda r: r == old(d).get(k, 0) and d[k] == r)
        ensures(len(d) == len(old(d)) + (0 if k in old(d) else 1))
    return d[k]


def peek(d: defaultdict[str, int], k: str) -> int:
    if SPEC:
        ensures(lambda r: r == (d[k] if k in d else 0))
    return d.get(k, 0)


def same(a: str, b: str) -> int:
    if SPEC:
        ensures(lambda r: r == (1 if a == b else 2))
    d: defaultdict[str, int] = defaultdict(int)
    if d[a] == d[b]:
        return len(d)
    return 0


def chain(start: int) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    following: defaultdict[int, int] = defaultdict(int)
    return following[following[start]]


def total(d: defaultdict[str, int]) -> int:
    n = 0
    for k in d:
        n += d[k]
    return n + sum(d[k] for k in d)


def texts(k: int) -> str:
    if SPEC:
        ensures(lambda r: r == "a")
    found: defaultdict[int, str] = defaultdict(str)
    found[k] += "a"
    return found[k]


def sets(xs: list[tuple[int, int]]) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    seen: defaultdict[int, set[int]] = defaultdict(set)
    n = 0
    for a, b in xs:
        if SPEC:
            invariant(n >= 0)
        if b not in seen[a]:
            seen[a].add(b)
            n += 1
    return n


class Votes:
    def __init__(self) -> None:
        if SPEC:
            ensures(self.counts == {})
        self.counts: defaultdict[str, int] = defaultdict(int)

    @mutating
    def vote(self, name: str) -> int:
        if SPEC:
            ensures(lambda r: r == old(self.counts).get(name, 0) + 1 and self.counts.get(name, 0) == r)
        self.counts[name] += 1
        return self.counts[name]


def twice(name: str) -> int:
    if SPEC:
        requires(name != "")
        ensures(lambda r: r == 2)
    votes = Votes()
    votes.vote(name)
    return votes.vote(name)
