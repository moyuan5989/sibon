# adder: 2027
# id: A1b
# title: augmented assignment stores into a row its right-side call replaced
# source: docs/research/05_design_review.md A1
# cause: non-name-reference
# stage: types
# expect: S416
# fix: DESIGN 4.4, a procedure call only as the whole right side of a plain assignment
# run: run()
# cpython: [[0]]
# model: [[6]] in Python's order, [[1]] with the call hoisted
from adder import Mut


def reset(rows: Mut[list[list[int]]]) -> int:
    rows[0] = [0]
    return 1


def step(rows: Mut[list[list[int]]]) -> None:
    rows[0][0] += reset(rows)


def run() -> list[list[int]]:
    rows = [[5]]
    step(rows)
    return rows
