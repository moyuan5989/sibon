# adder: 2027
# id: R11b
# title: a lambda returns a row of a captured list
# source: review of the semantics
# cause: non-name-reference
# stage: borrow
# expect: S506
# fix: the body of a lambda counts as returned
# run: main()
# cpython: 22
# model: 21
from collections.abc import Callable


def bump(g: Callable[[int], list[int]]) -> int:
    row = g(0)
    row.append(9)
    return len(row)


def main() -> int:
    grid = [[1], [2]]
    n = bump(lambda i: grid[i])
    return n * 10 + len(grid[0])
