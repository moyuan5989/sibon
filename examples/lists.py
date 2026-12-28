# sibon: 2027
"""Generic functions: proved once, for every type."""
from collections.abc import Callable, Sequence

from sibon import SPEC, done, ensures, invariant


def position[T](xs: Sequence[T], wanted: T) -> int | None:
    if SPEC:
        ensures(lambda r: wanted not in xs if r is None else 0 <= r < len(xs) and xs[r] == wanted and wanted not in xs[:r])
    for i, x in enumerate(xs):
        if SPEC:
            invariant(0 <= i <= len(xs) and wanted not in xs[:i])
        if x == wanted:
            return i
    return None


def unique[T](xs: list[T]) -> list[T]:
    """Every element once, in the order of its first occurrence."""
    if SPEC:
        ensures(lambda r: set(r) == set(xs))
        ensures(lambda r: len(r) == len(set(xs)))
    seen: set[T] = set()
    out: list[T] = []
    for x in xs:
        if SPEC:
            invariant(seen == set(done(xs)) and seen == set(out) and len(out) == len(seen))
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def split_by[T](xs: list[T], test: Callable[[T], bool]) -> tuple[list[T], list[T]]:
    if SPEC:
        ensures(lambda r: r[0] == [x for x in xs if test(x)] and r[1] == [x for x in xs if not test(x)])
        ensures(lambda r: len(r[0]) + len(r[1]) == len(xs))
    yes: list[T] = []
    no: list[T] = []
    for x in xs:
        if SPEC:
            invariant(yes == [y for y in done(xs) if test(y)] and no == [y for y in done(xs) if not test(y)])
            invariant(len(yes) + len(no) == len(done(xs)))
        if test(x):
            yes.append(x)
        else:
            no.append(x)
    return yes, no


def small_first(ns: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(ns))
    small, large = split_by(ns, lambda n: n < 10)
    return small + large
