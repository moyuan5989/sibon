# adder: 2027
# id: AA1
# title: when are the children's arguments evaluated?
# source: docs/research/06_async_review.md AA1
# cause: effect-order
# stage: async
# expect: accept
# fix: DESIGN 4.9, evaluate every child's arguments (the whole generator for gather_all) before any child runs
# run: lookup_all(http, {"p": "https://p/", "q": "https://q/"}, ("p", "q", "zz"))
# cpython: raises KeyError, and no request is made
# model: the same, under the 4.9 order
from typing import Protocol

from adder import SPEC, Capability, raises
from adder.aio import gather_all


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        raise NotImplementedError


async def fetch_n(http: Http, url: str, n: int) -> int:
    body = await http.get(url)
    return len(body) + n


async def lookup_all(http: Http, d: dict[str, str], ks: tuple[str, ...]) -> int:
    if SPEC:
        raises(KeyError, any(k not in d for k in ks))
    ns = await gather_all((fetch_n(http, d[k], 1) for k in ks))
    return sum(ns)
