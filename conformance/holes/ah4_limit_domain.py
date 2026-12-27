# adder: 2027
# id: AH4
# title: gather_all's limit has no domain
# source: docs/research/06_async_review.md AH4
# cause: builtin-table
# stage: verify
# expect: unproved
# fix: DESIGN 4.9, limit >= 1 is a proof obligation; adder.aio raises ValueError at the call (done)
# run: total_len(http, ("https://a/", "https://b/"), 0)
# cpython: raises ValueError
# history: with the old aio, width 0 never returned and width -1 raised ValueError from Semaphore
# model: 30 for every width
from typing import Protocol

from adder import SPEC, Capability, ensures
from adder.aio import gather_all


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        raise NotImplementedError


async def fetch_len(http: Http, url: str) -> int:
    body = await http.get(url)
    return len(body)


async def total_len(http: Http, urls: tuple[str, ...], width: int) -> int:
    if SPEC:
        ensures(lambda n: n >= 0)
    sizes = await gather_all((fetch_len(http, u) for u in urls), limit=width)
    return sum(sizes)
