# adder: 2027
# id: AA4
# title: except* hands the handler an exception group
# source: docs/research/06_async_review.md AA4
# cause: representation
# stage: L0
# expect: S119
# fix: DESIGN 4.5, except* is not in the subset
# run: code_of(3)
# cpython: raises AttributeError
# model: 3
from dataclasses import dataclass


@dataclass(slots=True)
class Bad(Exception):
    code: int


def fail(n: int) -> int:
    raise Bad(n)


def code_of(n: int) -> int:
    code = 0
    try:
        fail(n)
    except* Bad as e:
        code = e.code
    return code
