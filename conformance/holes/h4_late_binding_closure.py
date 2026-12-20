# adder: 2027
# id: H4
# title: a closure captures a loop-body variable, CPython binds late
# source: docs/research/05_design_review.md H4
# cause: non-name-reference
# stage: L0
# expect: S112
# fix: DESIGN 4.3 O10a, function values are second class (a lambda only in argument position)
# run: late((1, 2, 3))
# cpython: 5
# model: 3
from collections.abc import Callable


def late(xs: tuple[int, ...]) -> int:
    acc = 0
    g: Callable[[], int] = lambda: 0
    for x in xs:
        y = x
        acc += g()
        g = lambda: y
    return acc
