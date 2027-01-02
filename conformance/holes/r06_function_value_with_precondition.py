# sibon: 2027
# id: R6
# title: a function value loses the precondition of its function
# cause: outside-model
# stage: verify
# expect: unproved
# fix: a named function value must not fail for any value that it can get
# run: main()
# cpython: 'app raised ZeroDivisionError'
# model: a violated obligation
from collections.abc import Callable
from typing import Annotated

from annotated_types import Ge


def inv(x: Annotated[int, Ge(1)]) -> int:
    return 10 // x


def app(g: Callable[[int], int]) -> int:
    return g(0)


def main() -> str:
    try:
        _ = app(inv)
    except ZeroDivisionError:
        return "app raised ZeroDivisionError"
    return "ok"
