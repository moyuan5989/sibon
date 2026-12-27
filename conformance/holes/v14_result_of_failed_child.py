# adder: 2027
# id: V14
# title: a child that raises is assumed to have a result
# source: external review of version 0.2
# cause: invariant
# stage: verify
# expect: unproved
# fix: only a normal return has a result (done)
# run: f()
# cpython: 1
# model: 0
from adder import SPEC, ensures, Mut, raises, invariant
from adder.aio import gather
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class Empty:
    @invariant
    def valid(self) -> bool:
        return False

async def stop() -> None:
    if SPEC:
        raises(ValueError, True)
    raise ValueError

async def change(xs: Mut[list[int]]) -> Empty:
    if SPEC:
        raises(ValueError, True)
    raise ValueError

async def f() -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    xs: list[int] = []
    try:
        await gather(stop(), change(xs))
    except ValueError:
        return 1
    return 0
