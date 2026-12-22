# adder: 2027
# id: R6
# title: a function value loses the precondition of its function
# source: docs/research/06_spec_review.md R6
# cause: outside-model
# stage: types
# expect: S417
# fix: spec 3.4 S417, a named function value is total
# run: main()
# cpython: 'app raised ZeroDivisionError'
# model: a violated precondition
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
