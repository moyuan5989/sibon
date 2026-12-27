# adder: 2027
# id: V18
# title: a method that changes its object is passed as a function value
# source: external review of version 0.2
# cause: non-name-reference
# stage: types
# expect: S417
# fix: only methods that change nothing are function values (done)
# run: f()
# cpython: 2
# model: 0
from collections.abc import Callable
from dataclasses import dataclass
from adder.aio import gather_all
from adder import SPEC, ensures, mutating

@dataclass(slots=True)
class Counter:
    n: int

    @mutating
    def inc(self) -> int:
        self.n += 1
        return self.n

async def ask(g: Callable[[], int]) -> int:
    return g()

async def f() -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    c = Counter(0)
    _ = await gather_all(ask(c.inc) for i in range(2))
    return c.n
