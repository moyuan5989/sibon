# adder: 2027
# id: A9
# title: a name assigned in a dead spec block is still a CPython local
# source: docs/research/05_design_review.md A9
# cause: name-binding
# stage: L0
# expect: S124
# fix: DESIGN 5.5, a ghost name differs from every name executable code reads, globals included
# run: mean((1, 2, 3))
# cpython: raises UnboundLocalError
# model: 2
from adder import SPEC, requires


def total(xs: tuple[int, ...]) -> int:
    return sum(xs)


def mean(xs: tuple[int, ...]) -> int:
    if SPEC:
        requires(len(xs) > 0)
    if SPEC:
        total = sum(xs)
        assert total == sum(xs)
    return total(xs) // len(xs)
