# adder: 2027
# id: A4
# title: recursion through a function value escapes the termination check
# source: docs/research/05_design_review.md A4
# cause: termination
# stage: types
# expect: reject
# fix: DESIGN 4.6, a function may not be passed as a value inside its own call-graph component
# run: bogus(0)
# cpython: raises RecursionError
# model: transparent unfolding gives bogus(0) == bogus(0) + 1, which proves anything
from collections.abc import Callable


def apply(g: Callable[[int], int], n: int) -> int:
    return g(n)


def bogus(n: int) -> int:
    return apply(bogus, n) + 1
