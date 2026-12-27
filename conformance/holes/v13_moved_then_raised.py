# adder: 2027
# id: V13
# title: a call takes a value over, raises, and the handler reads the value
# source: external review of version 0.2
# cause: flow-state
# stage: borrow
# expect: S501
# fix: an exception leaves a call after its arguments are handed over and before its result is bound (done)
# run: f()
# cpython: 1
# model: 0
from adder import SPEC, ensures, Own, raises
from adder.aio import gather

async def take(pair: Own[tuple[list[int], int]]) -> list[int]:
    if SPEC:
        raises(ValueError, True)
    pair[0].append(1)
    raise ValueError

async def zero() -> int:
    return 0

async def f() -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    pair = ([0], 0)
    try:
        pair = await gather(take(pair), zero())
    except ValueError:
        return pair[0][-1]
    return 0
