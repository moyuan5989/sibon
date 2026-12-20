# adder: 2027
# id: A7
# title: a view is passed together with its root as Mut
# source: docs/research/05_design_review.md A7
# cause: non-name-reference
# stage: borrow
# expect: reject
# fix: DESIGN 4.3 O5, a view argument stands for its origin path
# run: caller(Matrix([[1, 2]]))
# cpython: 102
# model: 3
from dataclasses import dataclass

from adder import Mut


@dataclass(slots=True)
class Matrix:
    rows: list[list[int]]


def clobber(m: Mut[Matrix], row: list[int]) -> int:
    m.rows[0][0] = 100
    return sum(row)


def caller(m: Mut[Matrix]) -> int:
    row = m.rows[0]
    return clobber(m, row)
