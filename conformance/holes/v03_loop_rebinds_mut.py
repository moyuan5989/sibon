# adder: 2027
# id: V3
# title: a loop variable takes the name of a `Mut` parameter
# source: docs/research/08_implementation_review.md V3
# cause: name-binding
# stage: L0
# expect: S139
# fix: spec 4.4, every binding form counts
# run: main()
# cpython: [7]
# model: 2
from adder import Mut


def g(xs: Mut[list[int]], n: int) -> int:
    total = 0
    for xs in range(n):
        total += xs
    return total


def main() -> list[int]:
    ys = [7]
    g(ys, 3)
    return ys
