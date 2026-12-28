# sibon: 2027
# id: V11
# title: a change is written back through an index that the call itself has changed
# cause: effect-order
# stage: verify
# expect: unproved
# fix: an index is evaluated once, before the call
# run: f()
# cpython: raises IndexError
# model: 0
from dataclasses import dataclass
from sibon import SPEC, Mut, ensures
from sibon.aio import gather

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
