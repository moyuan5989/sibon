# sibon: 2027
# id: V27
# title: the index of a target is evaluated after the targets before it
# cause: flow-state
# stage: verify
# expect: unproved
# fix: check the targets of an assignment in order, each with what is known after the one before
# run: put("a")
# cpython: raises IndexError
# model: raises IndexError
from sibon import SPEC, ensures


def put(y: str | None) -> int:
    if SPEC:
        ensures(lambda r: r == 1)
    x: str | None = None
    a = [0]
    x, a[1 if x is not None else 0] = y, 1
    return a[0]
