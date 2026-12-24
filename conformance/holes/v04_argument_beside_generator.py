# adder: 2027
# id: V4
# title: an argument next to a generator expression changes what it iterates over
# source: docs/research/08_implementation_review.md V4
# cause: effect-order
# stage: L0
# expect: S116
# fix: spec 6.1, the other arguments are constants, names or lambdas
# run: f([1, 2, 3])
# cpython: 3
# model: 9
from adder import Own


def drain(xs: Own[list[int]]) -> int:
    n = len(xs)
    xs.clear()
    return n


def f(xs: Own[list[int]]) -> int:
    return sum((x for x in xs), start=drain(xs))
