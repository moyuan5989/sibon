# adder: 2027
# id: H3
# title: raise in finally replaces an in-flight RecursionError
# source: docs/research/05_design_review.md H3
# cause: abort-replaced
# stage: L0
# expect: S120
# fix: DESIGN 4.5, a finally block cannot raise
# run: (probe(10), probe(5000))
# cpython: (2, 1)
# model: (2, 2)
from adder import SPEC, decreases, ensures, requires


class Retry(Exception):
    pass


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
        try:
            stage = 1
            _ = depth(n)
            stage = 2
        finally:
            raise Retry
    except Retry:
        pass
    return stage
