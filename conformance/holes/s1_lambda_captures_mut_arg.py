# adder: 2027
# id: SC1
# title: an argument lambda captures a variable passed as Mut in the same call
# source: docs/DESIGN.md 14.2, self-check item 1
# cause: non-name-reference
# stage: borrow
# expect: reject
# fix: DESIGN 4.3 O5, a lambda argument borrows the mutable variables it captures
# run: caller()
# cpython: 7
# model: 5
from collections.abc import Callable

from adder import Mut


def apply(xs: Mut[list[int]], f: Callable[[int], int]) -> int:
    xs[0] = 7
    return f(0)


def caller() -> int:
    xs = [5]
    return apply(xs, lambda i: xs[i])
