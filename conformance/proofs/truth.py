# sibon: 2027
"""Values that are not `bool` as conditions, and `or` and `and` that give an operand: every function is proved."""
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, Mut, Own, ensures, invariant, old


@dataclass(frozen=True)
class Point:
    x: int
    label: str | None


def first(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == (xs[0] if len(xs) > 0 else -1))
    if xs:
        return xs[0]
    return -1


def shown(name: str | None) -> str:
    if SPEC:
        ensures(lambda r: r == (name if name is not None and name != "" else "nobody"))
    return name or "nobody"


def found(names: dict[str, str], key: str) -> str:
    if SPEC:
        ensures(lambda r: r == (names[key] if key in names and names[key] != "" else "none"))
    return names.get(key) or "none"


def across(p: Point | None) -> int:
    if SPEC:
        ensures(lambda r: r == (p.x if p is not None else 0))
    if not p:
        return 0
    return p.x


def maybe(p: Point | None) -> int | None:
    if SPEC:
        ensures(lambda r: r == (p.x if p is not None else None))
    return p and p.x


def label(p: Point | None) -> str:
    if SPEC:
        ensures(lambda r: r == (p.label if p is not None and p.label is not None and p.label != "" else "-"))
    return (p and p.label) or "-"


def emptied(xs: Mut[list[int]]) -> int:
    if SPEC:
        ensures(lambda n: len(xs) == 0 and n == len(old(xs)))
    n = 0
    while xs:
        if SPEC:
            invariant(n + len(xs) == len(old(xs)))
        xs.pop()
        n += 1
    return n


def known(n: int | None) -> int:
    if SPEC:
        ensures(lambda r: r == (n if n is not None else 0))
    return n or 0


def quotient(n: int, m: int) -> int:
    if SPEC:
        ensures(lambda r: r == (0 if n == 0 else m // n))
    return n and m // n


def kept(xs: list[str], every: bool) -> list[str]:
    if SPEC:
        ensures(lambda r: r == [x for x in xs if every or len(x) > 0])
    return [x for x in xs if every or x]


def one_of(a: str, b: str, c: str) -> str:
    if SPEC:
        ensures(lambda r: r == (a if a != "" else b if b != "" else c))
    return a or b or c


def given(xs: Own[list[int] | None]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) > 0 and r[-1] == 1)
    ys = xs or []
    ys.append(1)
    return ys


def blank(texts: list[str]) -> bool:
    if SPEC:
        ensures(lambda r: r == all(t == "" for t in texts))
    return not any(t for t in texts)


def rows(grid: list[list[int]]) -> int:
    if SPEC:
        ensures(lambda r: r == (len(grid[0]) if len(grid) > 0 else 0))
    if grid and grid[0]:
        return len(grid[0])
    return 0


def chosen(x: Own[list[int]], y: Own[list[int]], left: bool) -> list[int]:
    if SPEC:
        ensures(lambda r: r == (old(x) if left or len(old(y)) == 0 else old(y)))
    if (x if left else y):
        return x if left else y
    return x


def either(flag: bool, text: str) -> bool | str:
    if SPEC:
        ensures(lambda r: isinstance(r, bool) == flag)
    return flag or text


def merged(n: int, m: int) -> int:
    if SPEC:
        ensures(lambda r: r != 0)
    return (n | m) or 1


def shorter(names: dict[str, str], keys: list[str]) -> list[str]:
    if SPEC:
        ensures(lambda r: all(len(name) > 0 for name in r))
    return [names.get(k) or k for k in keys if names.get(k) or k]


def corner(p: tuple[int, int] | None, q: tuple[int, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == (p[0] if p is not None else q[0] if len(q) > 0 else 0))
    return p[0] if p else q[0] if q else 0
