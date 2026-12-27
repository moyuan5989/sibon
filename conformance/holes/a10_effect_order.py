# adder: 2027
# id: A10
# title: order of effects inside one statement on exception exits
# source: design review
# cause: effect-order
# stage: spec
# expect: accept
# fix: each statement form has a stated evaluation order
# run: pair([0, 0], 0, 5)
# cpython: raises IndexError, after xs[0] was assigned
# model: must match CPython once the order is specified
from adder import Mut


def pair(xs: Mut[list[int]], i: int, j: int) -> None:
    xs[i], xs[j] = 1, 2
