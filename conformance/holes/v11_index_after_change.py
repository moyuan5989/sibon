# adder: 2027
# id: V11
# title: a change is written back through an index that the call itself has changed
# source: external review of version 0.2
# cause: effect-order
# stage: verify
# expect: unproved
# fix: an index is evaluated once, before the call (done)
# run: f()
# cpython: raises IndexError
# model: 0
from dataclasses import dataclass
from adder import SPEC, Mut, ensures
from adder.aio import gather

@dataclass(slots=True)
class P:
    i: int

async def flip(p: Mut[P]) -> None:
    if SPEC:
        ensures(p.i == 1)
    p.i = 1

async def clear(xs: Mut[list[int]]) -> None:
    xs.clear()

async def f() -> int:
    p = P(0)
    rows = [[1], [2]]
    await gather(flip(p), clear(rows[p.i]))
    return rows[0][0]
