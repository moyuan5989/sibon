# adder: 2027
# id: V17
# title: a method takes `self` by keyword only
# source: external review of version 0.2
# cause: name-binding
# stage: types
# expect: S404
# fix: the first parameter of a method is positional (done)
# run: f()
# cpython: raises TypeError
# model: 1
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class A:
    async def get(*, self: A) -> int:
        return 1

async def f() -> int:
    return await A().get()
