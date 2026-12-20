# adder: 2027
# id: AH5
# title: clone duplicates a @mutating capability
# source: docs/research/06_async_review.md AH5
# cause: representation
# stage: types
# expect: reject
# fix: DESIGN 4.3, clone is unavailable on any type that contains a capability
# cpython: over a file holding abcdefgh, twice gives (b'abef', b'cdgh')
# model: (b'abcd', b'abcd')
from typing import Protocol

from adder import Capability, Mut, Own, clone, mutating
from adder.aio import gather


class Reader(Capability, Protocol):
    @mutating
    async def read(self, n: int) -> bytes:
        raise NotImplementedError


async def take(r: Mut[Reader], n: int) -> bytes:
    a = await r.read(n)
    b = await r.read(n)
    return a + b


async def twice(r: Own[Reader]) -> tuple[bytes, bytes]:
    other = clone(r)
    return await gather(take(r, 2), take(other, 2))
