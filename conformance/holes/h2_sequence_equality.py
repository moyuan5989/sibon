# adder: 2027
# id: H2
# title: == on two Sequence parameters compares a list with a tuple
# source: design review
# cause: representation
# stage: types
# expect: S411
# fix: read-only parameter types have no == (write tuple(a) == tuple(b))
# run: caller()
# cpython: False
# model: True
from collections.abc import Sequence


def same(a: Sequence[int], b: Sequence[int]) -> bool:
    return a == b


def caller() -> bool:
    return same([1, 2], (1, 2))
