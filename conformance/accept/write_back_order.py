# adder: 2027
# id: write-back-order
# title: a result assigned to the argument itself is stored after the write-back
# run: main()
# cpython: [7]
# model: [7]
from adder import Mut


def grow(xs: Mut[list[int]]) -> list[int]:
    xs.append(1)
    return [7]


def main() -> list[int]:
    xs = [0]
    xs = grow(xs)
    return xs
