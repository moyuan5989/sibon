# adder: 2027
# id: H2
# title: == on two Sequence parameters compares a list with a tuple
# source: docs/research/05_design_review.md H2
# cause: representation
# stage: types
# expect: reject
# fix: DESIGN 4.2, read-only parameter types have no == (write tuple(a) == tuple(b))
# run: caller()
# cpython: False
# model: True
from collections.abc import Sequence


def same(a: Sequence[int], b: Sequence[int]) -> bool:
    return a == b


def caller() -> bool:
    return same([1, 2], (1, 2))
