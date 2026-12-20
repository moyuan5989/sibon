# adder: 2027
# id: AH1
# title: a generator handed to gather_all is consumed late when gather_all is a child
# source: docs/research/06_async_review.md AH1
# cause: non-name-reference
# stage: async
# expect: accept
# fix: adder.aio.gather_all consumes its iterable at the call (done); DESIGN 4.3 generator row, 4.9
# run: grid(http, ("a", "b", "c"), ("1", "2"))
# cpython: [['a1', 'a2'], ['b1', 'b2'], ['c1', 'c2']]
# history: the old aio gave [['c1', 'c2']] three times, with no request for x = a
# model: [['a1', 'a2'], ['b1', 'b2'], ['c1', 'c2']]
from typing import Protocol

from adder import Capability
from adder.aio import gather_all


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        raise NotImplementedError


async def cell(http: Http, x: str, y: str) -> str:
    body = await http.get("https://h/" + x + "/" + y)
    return x + y


async def grid(http: Http, xs: tuple[str, ...], ys: tuple[str, ...]) -> list[list[str]]:
    return await gather_all((gather_all((cell(http, x, y) for y in ys)) for x in xs))
