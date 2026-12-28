# sibon: 2027
# id: V18
# title: a method that changes its object is passed as a function value
# cause: non-name-reference
# stage: types
# expect: S417
# fix: only methods that change nothing are function values
# run: f()
# cpython: 2
# model: 0
from collections.abc import Callable
from dataclasses import dataclass
from sibon.aio import gather_all
from sibon import SPEC, ensures, mutating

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
