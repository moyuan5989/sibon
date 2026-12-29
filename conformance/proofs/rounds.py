# sibon: 2027
"""What a round of a loop learns about old values holds for all rounds, without an invariant. Every function is proved."""
from __future__ import annotations

from sibon import SPEC, decreases, ensures, ghost, invariant, lemma, requires


def all_positive(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: r == all(x > 0 for x in xs))
    for x in xs:
        if x <= 0:
            return False
    return True


def index_of(xs: list[int], wanted: int) -> int | None:
    if SPEC:
        ensures(lambda r: r is None or 0 <= r < len(xs) and xs[r] == wanted and all(xs[j] != wanted for j in range(r)))
        ensures(lambda r: r is not None or wanted not in xs)
    for i in range(len(xs)):
        if xs[i] == wanted:
            return i
    return None


def has_pair(xs: tuple[int, ...], total: int) -> bool:
    if SPEC:
        ensures(lambda r: r == any(xs[i] + xs[j] == total for i in range(len(xs)) for j in range(i)))
    for i in range(len(xs)):
        for j in range(i):
            if xs[i] + xs[j] == total:
                return True
    return False


def zero_in_each(rows: list[list[int]]) -> bool:
    if SPEC:
        ensures(lambda r: r == all(any(x == 0 for x in row) for row in rows))
    for row in rows:
        if 0 not in row:
            return False
    return True


def small_are_even(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: r == all(x > 10 or x % 2 == 0 for x in xs))
    for x in xs:
        if x > 10:
            continue
        rest = x % 2
        if rest == 1:
            return False
    return True


def end_of_run(xs: list[int]) -> int:
    if SPEC:
        requires(len(xs) > 0)
        ensures(lambda r: 0 < r <= len(xs) and all(xs[j] == xs[0] for j in range(1, r)))
        ensures(lambda r: r == len(xs) or xs[r] != xs[0])
    end = len(xs)
    for i in range(1, len(xs)):
        if SPEC:
            invariant(end == len(xs))
        if xs[i] != xs[0]:
            end = i
            break
    return end


def first_drop(xs: list[int]) -> int | None:
    if SPEC:
        requires(all(x > 0 for x in xs))
        ensures(lambda r: r is None or 0 < r < len(xs) and any(xs[j] > xs[r] for j in range(r)))
    top = 0
    for i in range(len(xs)):
        if SPEC:
            invariant(top == 0 if i == 0 else any(xs[j] == top for j in range(i)))
        if xs[i] < top:
            return i
        top = xs[i]
    return None


def first_of(xs: list[int], default: int) -> int:
    if SPEC:
        ensures(lambda r: r == (xs[0] if len(xs) > 0 else default))
    for x in xs:
        return x
    return default


@ghost
def total(xs: tuple[int, ...]) -> int:
    return 0 if len(xs) == 0 else total(xs[:-1]) + xs[-1]


@lemma
def grows(xs: tuple[int, ...], n: int) -> None:
    if SPEC:
        requires(0 <= n <= len(xs) and all(x >= 0 for x in xs))
        ensures(total(xs[:n]) <= total(xs))
        decreases(len(xs) - n)
    if n < len(xs):
        assert xs[:n + 1][:-1] == xs[:n]
        grows(xs, n + 1)


@lemma
def every_start_is_smaller(xs: tuple[int, ...]) -> None:
    if SPEC:
        requires(all(x >= 0 for x in xs))
        ensures(all(total(xs[:n]) <= total(xs) for n in range(len(xs))))
    for n in range(len(xs)):
        grows(xs, n)
