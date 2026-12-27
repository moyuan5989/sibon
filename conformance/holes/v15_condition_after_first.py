# adder: 2027
# id: V15
# title: the condition of `tuple[T, ...]` is checked for the first component of a fixed tuple only
# source: external review of version 0.2
# cause: representation
# stage: verify
# expect: unproved
# fix: every component has to satisfy it (done)
# run: f()
# cpython: 2
# model: 1
from typing import Literal
from adder import SPEC, ensures

def f() -> int:
    if SPEC:
        ensures(lambda r: r == 1)
    pair = (1, 2)
    row: tuple[Literal[1], ...] = pair
    for i in range(1):
        row = pair
    return row[1] if len(row) > 1 else 1
