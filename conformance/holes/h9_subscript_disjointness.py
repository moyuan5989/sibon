# adder: 2027
# id: H9
# title: O5 written as i != j admits grid[1] and grid[-1]
# source: docs/research/05_design_review.md H9
# cause: non-name-reference
# stage: verify
# expect: reject
# fix: DESIGN 4.3 O5, compare indices after normalisation
# run: caller()
# cpython: 1
# model: 0
from adder import SPEC, Mut, ensures, requires


def set_both(a: Mut[list[int]], b: Mut[list[int]]) -> None:
    if SPEC:
        requires(len(a) > 0 and len(b) > 0)
        ensures(a[0] == 0 and b[0] == 1)
    a[0] = 0
    b[0] = 1


def caller() -> int:
    grid = [[5], [6]]
    i = 1
    j = -1
    set_both(grid[i], grid[j])
    return grid[i][0]
