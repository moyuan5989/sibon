# sibon: 2027
"""Generic functions: proved once, used for many types."""
from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass

from sibon import SPEC, Mut, done, ensures, invariant, lemma, old, raises, requires


@dataclass(frozen=True, slots=True)
class Point:
    x: int
    y: int


def last[T](xs: list[T]) -> T | None:
    if SPEC:
        ensures(lambda r: r == xs[-1] if len(xs) > 0 else r is None)
    if len(xs) == 0:
        return None
    return xs[-1]


def index_of[T](xs: Sequence[T], x: T) -> int:
    if SPEC:
        raises(ValueError, x not in xs)
        ensures(lambda r: 0 <= r < len(xs) and xs[r] == x and x not in xs[:r])
    for i, y in enumerate(xs):
        if SPEC:
            invariant(0 <= i <= len(xs) and x not in xs[:i])
        if y == x:
            return i
    raise ValueError


def push[T](xs: Mut[list[T]], x: T) -> None:
    if SPEC:
        ensures(xs == old(xs) + [x])
    xs.append(x)


def unique[T: Hashable](xs: list[T]) -> list[T]:
    if SPEC:
        ensures(lambda r: all(x in r for x in xs) and all(x in xs for x in r))
    seen: set[T] = set()
    out: list[T] = []
    for x in xs:
        if SPEC:
            invariant(all(y in out for y in done(xs)) and all(y in done(xs) for y in out))
            invariant(all(y in out for y in seen) and all(y in seen for y in out))
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def mapped[T, U](xs: list[T], f: Callable[[T], U]) -> list[U]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs) and all(r[i] == f(xs[i]) for i in range(len(xs))))
    return [f(x) for x in xs]


def first_where[T](xs: tuple[T, ...], test: Callable[[T], bool]) -> T | None:
    if SPEC:
        ensures(lambda r: r is not None or all(not test(x) for x in xs))
    if len(xs) == 0:
        return None
    if test(xs[0]):
        return xs[0]
    return first_where(xs[1:], test)


def swap[A, B](pair: tuple[A, B]) -> tuple[B, A]:
    if SPEC:
        ensures(lambda r: r[0] == pair[1] and r[1] == pair[0])
    return pair[1], pair[0]


def last_x(ps: list[Point]) -> int:
    if SPEC:
        requires(len(ps) > 0)
        ensures(lambda r: r == ps[-1].x)
    p = last(ps)
    assert p is not None
    return p.x


def lengths(names: list[str]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(names) and all(r[i] == len(names[i]) for i in range(len(names))))
    return mapped(names, lambda s: len(s))


def mixed() -> int:
    if SPEC:
        ensures(lambda r: r == 1)
    a, b = swap((1, "a"))
    xs = [3, 4]
    push(xs, 5)
    assert xs[2] == 5
    return index_of(xs, 4)


def grouped[K, V](pairs: list[tuple[K, V]]) -> dict[K, V]:
    if SPEC:
        ensures(lambda r: all(k in r for k, _ in pairs))
    out: dict[K, V] = {}
    for k, v in pairs:
        if SPEC:
            invariant(all(a in out for a, _ in done(pairs)))
        out[k] = v
    return out


def twice[T](x: T) -> tuple[T, T]:
    if SPEC:
        ensures(lambda r: r[0] == x and r[1] == x)
    return x, x


def four_times[S](x: S) -> tuple[tuple[S, S], tuple[S, S]]:
    if SPEC:
        ensures(lambda r: r[1][0] == x)
    return twice(twice(x))


@lemma
def last_added[T](xs: tuple[T, ...], x: T) -> None:
    if SPEC:
        ensures((xs + (x,))[len(xs)] == x)


def labels(names: list[int | str]) -> bool:
    if SPEC:
        ensures(lambda r: r == (len(names) > 0))
    found = grouped([(1, "a"), (2, "b")])
    assert 2 in found and four_times(True)[1][0]
    if SPEC:
        last_added((1, 2), 3)
    return last(names) is not None


def same_order(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs))
    return sorted(xs, key=twice)
