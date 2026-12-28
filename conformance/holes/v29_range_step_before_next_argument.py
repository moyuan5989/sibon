# sibon: 2027
# id: V29
# title: `range` checks its step before the next argument is evaluated
# cause: effect-order
# stage: verify
# expect: unproved
# fix: the check is an operation of its own, where the `range` is made
# run: first()
# cpython: 1
# model: 1
from sibon import SPEC, ensures


def first() -> int:
    if SPEC:
        ensures(lambda r: r == 2)
    step = 0
    try:
        return sum(range(0, 1, step), 1 // 0)
    except ValueError:
        return 1
    except ZeroDivisionError:
        return 2
