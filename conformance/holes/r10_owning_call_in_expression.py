# adder: 2027
# id: R10
# title: a call that takes ownership changes an operand already evaluated
# source: docs/research/06_spec_review.md R10
# cause: effect-order
# stage: borrow
# expect: reject
# fix: spec 4.3, an evaluated operand is borrowed until it is used
# run: main()
# cpython: (2, 0, 2, [1, 9, 1, 9])
# model: (22, 1, 5, [1, 1, 9])
from adder import Own


def drain(xs: Own[list[int]]) -> int:
    n = len(xs)
    xs.clear()
    return n


def pair(xs: list[int], n: int) -> int:
    return len(xs) * 10 + n


def by_call() -> int:
    xs = [1, 2]
    return pair(xs, drain(xs))


def by_method() -> int:
    xs = [1, 2]
    return xs.count(drain(xs))


def by_iterable() -> int:
    xs = [1, 2]
    return sum(xs, drain(xs))


def grow(xs: Own[list[int]]) -> list[int]:
    xs.append(9)
    return xs


def by_operator() -> list[int]:
    xs = [1]
    return xs + grow(xs)


def main() -> tuple[int, int, int, list[int]]:
    return (by_call(), by_method(), by_iterable(), by_operator())
