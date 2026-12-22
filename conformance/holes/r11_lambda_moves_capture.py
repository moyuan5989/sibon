# adder: 2027
# id: R11
# title: a lambda hands over a captured list each time it is called
# source: docs/research/06_spec_review.md R11
# cause: non-name-reference
# stage: borrow
# expect: reject
# fix: spec 4.3, captured names are borrowed in a lambda
# run: main()
# cpython: 20
# model: 22
from collections.abc import Callable

from adder import Own


def drain(xs: Own[list[int]]) -> int:
    n = len(xs)
    xs.clear()
    return n


def twice(g: Callable[[], int]) -> int:
    a = g()
    return a * 10 + g()


def main() -> int:
    xs = [1, 2]
    return twice(lambda: drain(xs))
