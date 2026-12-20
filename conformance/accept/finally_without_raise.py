# adder: 2027
# id: fix-H3
# title: a finally block that cannot raise; aborts propagate
# run: probe(10)
# cpython: 2
# model: 2
from adder import SPEC, decreases, ensures, requires


def depth(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == n)
        decreases(n)
    if n == 0:
        return 0
    return depth(n - 1) + 1


def probe(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == 2)
    stage = 0
    try:
        stage = 1
        _ = depth(n)
        stage = 2
    finally:
        stage = stage + 0
    return stage
