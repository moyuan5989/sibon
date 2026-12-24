# adder: 2027
# id: R8
# title: a default tuple contains a list
# source: docs/research/07_spec_review.md R8
# cause: non-name-reference
# stage: L0
# expect: S113
# fix: spec 4.6, a default is an immutable constant
# run: main()
# cpython: (1, 2)
# model: (1, 1)
from adder import Own


def f(t: Own[tuple[list[int], int]] = ([], 0)) -> int:
    t[0].append(1)
    return len(t[0])


def main() -> tuple[int, int]:
    return (f(), f())
