# sibon: 2027
# id: V10
# title: a view of an element overlaps a changed element with an unknown index
# cause: representation
# stage: borrow
# expect: S503
# fix: a view and an element with an index that is not literal count as overlapping
# run: f()
# cpython: 1
# model: 0
from sibon import SPEC, Mut, ensures


def fill(xs: Mut[list[int]], ys: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == len(ys))
    xs.append(1)
    return len(ys)


def f() -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    grid: list[list[int]] = [[]]
    i, j = 0, 0
    row = grid[i]
    return fill(grid[j], row)
