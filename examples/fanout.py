# sibon: 2027
"""Structured async. The prover reads `gather` sequentially: evaluate every child's arguments,
run the children one after another, each to its own exit, then merge the exits. Tasks cannot
share mutable state, so given the same capability answers no schedule can change a result."""
from typing import Protocol

from sibon import SPEC, Capability, Mut, ensures, old, raises, requires
from sibon.aio import gather, gather_all


class HttpError(Exception):
    pass


class Http(Capability, Protocol):
    """A stateless capability: any number of tasks may hold it at once."""

    async def get(self, url: str) -> str:
        if SPEC:
            requires(url.startswith("https://"))
            raises(HttpError)
        raise NotImplementedError


async def fetch_len(http: Http, url: str) -> int:
    if SPEC:
        requires(url.startswith("https://"))
        raises(HttpError)
        ensures(lambda n: n >= 0)
    body = await http.get(url)
    return len(body)


async def total_len(http: Http, urls: tuple[str, ...]) -> int:
    """One request per URL, at most eight in flight. `http` is borrowed read-only by every child."""
    if SPEC:
        requires(all(u.startswith("https://") for u in urls))
        raises(HttpError)
        ensures(lambda n: n >= 0)
    sizes = await gather_all((fetch_len(http, u) for u in urls), limit=8)
    return sum(sizes)


async def record(http: Http, url: str, log: Mut[list[str]]) -> None:
    if SPEC:
        requires(url.startswith("https://"))
        raises(HttpError)
        ensures(len(log) == len(old(log)) + 1)
    body = await http.get(url)
    log.append(body)


async def record_both(http: Http, first: Mut[list[str]], second: Mut[list[str]]) -> None:
    """Each child borrows a different list exclusively. Passing `first` to both is rejected."""
    if SPEC:
        raises(HttpError, then=len(first) <= len(old(first)) + 1 and len(second) <= len(old(second)) + 1)     # the other call still ends
        ensures(len(first) == len(old(first)) + 1 and len(second) == len(old(second)) + 1)
    await gather(record(http, "https://a.example/", first), record(http, "https://b.example/", second))
