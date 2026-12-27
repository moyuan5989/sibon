# adder: 2027
# id: V9
# title: a condition on one member of a union is taken for all of them
# source: conformance/holes, review of refined unions
# cause: representation
# stage: types
# expect: S405
# fix: two members with the same type are rejected if one has a condition (done)
# run: least(0)
# cpython: 0
# model: at least 5
from typing import Annotated

from annotated_types import Ge

from adder import SPEC, ensures


def least(x: int | Annotated[int, Ge(5)]) -> int:
    if SPEC:
        ensures(lambda r: r >= 5)
    return x
