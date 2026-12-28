# sibon: 2027
# id: default-of-callee
# title: a default names a constant, whatever the caller calls its own variables
# run: f()
# cpython: (3, 10)
# model: (3, 10)
LIMIT = 10


def g(n: int = LIMIT) -> int:
    return n


def f() -> tuple[int, int]:
    LIMIT = 3
    return LIMIT, g()
