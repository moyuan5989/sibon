# sibon: 2027
# id: fix-H2
# title: compare read-only sequences as tuples
# run: caller()
# cpython: True
# model: True
from collections.abc import Sequence


def same(a: Sequence[int], b: Sequence[int]) -> bool:
    return tuple(a) == tuple(b)


def caller() -> bool:
    return same([1, 2], (1, 2))
