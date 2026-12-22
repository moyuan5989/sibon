# adder: 2027
# id: R3
# title: a failing operation in `finally` replaces an abort
# source: docs/research/06_spec_review.md R3
# cause: abort-replaced
# stage: verify
# expect: reject
# fix: spec 3.5 S423, a check in `finally` is an obligation
# run: main()
# cpython: (2, 1)
# model: a violated obligation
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
    d: dict[str, int] = {}
    stage = 0
    try:
        try:
            stage = 1
            _ = depth(n)
            stage = 2
        finally:
            _ = d["k"]
    except KeyError:
        pass
    return stage


def main() -> tuple[int, int]:
    return (probe(10), probe(5000))
