# adder: 2027
# id: R12
# title: a returned call changes the dictionary that the loop iterates over
# source: docs/research/06_spec_review.md R12
# cause: effect-order
# stage: borrow
# expect: reject
# fix: spec 4.4, `return` evaluates its value before the loop borrows end
# run: main()
# cpython: raises RuntimeError
# model: 100, or 22 after two handled errors
from adder import SPEC, Mut, raises


def push(d: Mut[dict[int, int]]) -> int:
    if SPEC:
        raises(ValueError, len(d) < 5)
    small = len(d) < 5
    d[len(d)] = 0
    if small:
        raise ValueError
    return 100


def main() -> int:
    d = {0: 0, 1: 0}
    n = 0
    for _k in d:
        n = n + 1
        try:
            return push(d)
        except ValueError:
            n = n + 10
    return n
