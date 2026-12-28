# sibon: 2027
"""Unpacking of values of any length, `setdefault` with a mutable value, and chains of equalities."""
from collections.abc import Sequence

from sibon import SPEC, Mut, done, ensures, invariant, old, raises, requires


def pair(line: str) -> tuple[str, int]:
    if SPEC:
        raises(ValueError)
    key, value = line.split("=")
    return key.strip(), int(value)


def safe(line: str) -> str:
    if SPEC:
        ensures(lambda r: len(line.split("=")) == 2 or r == "")
    parts = line.split("=")
    if len(parts) != 2:
        return ""
    key, value = parts
    return key + value


def three(xs: list[int]) -> int:
    if SPEC:
        raises(ValueError, len(xs) != 3)
        ensures(lambda r: r == xs[0] + xs[1] + xs[2])
    a, b, c = xs
    return a + b + c


def chars(s: str) -> str:
    if SPEC:
        requires(len(s) == 2)
        ensures(lambda r: r == s[1] + s[0])
    a, b = s
    return b + a


def swap(xs: Mut[list[int]]) -> None:
    if SPEC:
        requires(len(xs) == 2)
        ensures(xs == [old(xs)[1], old(xs)[0]])
    xs[1], xs[0] = xs


def group(words: list[str]) -> dict[int, list[str]]:
    if SPEC:
        ensures(lambda r: all(w in r[len(w)] for w in words if len(w) in r))
        ensures(lambda r: all(len(w) in r for w in words))
        ensures(lambda r: all(len(w) == k for k in r for w in r[k]))
    d: dict[int, list[str]] = {}
    for w in words:
        if SPEC:
            invariant(all(len(w) in d for w in done(words)))
            invariant(all(w in d[len(w)] for w in done(words)))
            invariant(all(len(w) == k for k in d for w in d[k]))
        d.setdefault(len(w), []).append(w)
    return d


def add(tags: Mut[dict[str, set[int]]], k: str, n: int) -> None:
    if SPEC:
        ensures(tags == old(tags) | {k: (old(tags)[k] if k in old(tags) else set()) | {n}})
    tags.setdefault(k, set()).add(n)


def caught(line: str) -> str:
    if SPEC:
        ensures(lambda r: "=" in line or r == "")
    try:
        k, v = line.split("=")
    except ValueError:
        return ""
    return k


def handled(xs: tuple[int, ...], ys: Sequence[str]) -> int:
    if SPEC:
        requires(len(xs) == 2 and len(ys) == 2)
    c, _ = ys
    _, d = xs
    return d + len(c)


def same(a: int, b: int, c: list[int], s: str, t: str) -> bool:
    if SPEC:
        ensures(lambda r: r == (a == b and b == len(c) and s == "x" and t == "x"))
    if s == t == "x":
        return a == b == len(c)
    return False


def split(date: str) -> tuple[int, int, int]:
    if SPEC:
        raises(ValueError, date.count("-") != 2)
    y, m, d = date.split("-")
    return len(y), len(m), len(d)
