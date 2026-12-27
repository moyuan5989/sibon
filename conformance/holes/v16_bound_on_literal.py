# adder: 2027
# id: V16
# title: a bound around `Literal` is ignored
# source: external review of version 0.2
# cause: representation
# stage: verify
# expect: unproved
# fix: a condition that belongs to no known type is refused, and `Literal` counts as `int` or `str` (done)
# run: f()
# cpython: 1
# model: 2
from typing import Literal, Annotated
from annotated_types import Ge

def f() -> Annotated[Literal[1, 2], Ge(2)]:
    return 1
