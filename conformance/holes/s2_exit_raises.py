# adder: 2027
# id: SC2
# title: __exit__ raises and replaces an in-flight RecursionError
# source: docs/DESIGN.md 14.2, self-check item 2
# cause: abort-replaced
# stage: L0
# expect: S106
# fix: DESIGN 4.5, with is only for context managers whose exit cannot raise
# run: (probe(10), probe(5000))
# cpython: (10, -1)
# model: (10, abort)
from adder import SPEC, decreases, requires


class Guard:
    def __enter__(self) -> int:
        return 0

    def __exit__(self, kind: object, value: object, tb: object) -> None:
        if value is not None:
            raise OSError("close failed")


def depth(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        decreases(n)
    if n == 0:
        return 0
    return depth(n - 1) + 1


def probe(n: int) -> int:
    try:
        with Guard():
            return depth(n)
    except OSError:
        return -1
