# adder: 2027
# id: AA3
# title: a @mutating method implements a plain Protocol method
# source: docs/research/06_async_review.md AA3
# cause: non-name-reference
# stage: types
# expect: reject
# fix: DESIGN 4.8, an implementation must have the Protocol method's receiver mode
# run: crawl(http, ("https://a/", "https://b/", "https://c/", "https://d/", "https://e/"))
# cpython: 1
# model: 5
from dataclasses import dataclass
from typing import Protocol

from adder import SPEC, Capability, Own, ensures, mutating, old
from adder.aio import gather_all


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        raise NotImplementedError


async def fetch_len(http: Http, url: str) -> int:
    body = await http.get(url)
    return len(body)


@dataclass(slots=True)
class Metered:
    inner: Http
    used: int

    @mutating
    async def get(self, url: str) -> str:
        if SPEC:
            ensures(lambda r: self.used == old(self).used + 1)
        before = self.used
        body = await self.inner.get(url)
        self.used = before + 1
        return body


async def crawl(http: Own[Http], urls: tuple[str, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == len(urls))
    meter = Metered(http, 0)
    sizes = await gather_all((fetch_len(meter, u) for u in urls))
    return meter.used
