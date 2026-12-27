# adder: 2027
# id: V12
# title: the target of a generator hides the variable that its iterable reads
# source: external review of version 0.2
# cause: name-binding
# stage: borrow
# expect: S503
# fix: the first iterable of a generator belongs to the scope around it (done)
# run: f()
# cpython: [2]
# model: [1]
from adder import SPEC, Mut, ensures
from adder.aio import gather, gather_all

async def put(xs: Mut[list[int]]) -> None:
    xs.append(1)

async def size(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == len(xs))
    return len(xs)

async def f() -> list[int]:
    if SPEC:
        ensures(lambda r: r == [1])
    rows = [[0]]
    _, sizes = await gather(put(rows[0]), gather_all(size(rows) for rows in rows))
    return sizes
