# adder: 2027
# id: R9
# title: `t[1]` and `t[-1]` count as different positions
# source: docs/research/06_spec_review.md R9
# cause: representation
# stage: borrow
# expect: reject
# fix: spec 4.1, static indices are normalised
# run: main()
# cpython: 33
# model: 22
from adder import Mut


def both(a: Mut[list[int]], b: Mut[list[int]]) -> int:
    a.append(1)
    b.append(2)
    return len(a) * 10 + len(b)


def main() -> int:
    t = ([5], [6])
    return both(t[1], t[-1])
