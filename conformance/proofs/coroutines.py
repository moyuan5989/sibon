# sibon: 2027
"""Capabilities, async functions, and `gather`."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Protocol

from sibon import SPEC, Capability, Mut, clone, decreases, ensures, invariant, mutating, old, raises, requires
from sibon.aio import gather, gather_all


class Down(Exception):
    pass


class Late(Exception):
    pass


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        if SPEC:
            requires(url.startswith("h"))
            raises(Down)
        raise NotImplementedError

    async def head(self, url: str, times: int = 1) -> int:
        if SPEC:
            requires(times >= 1)
            raises(Late, times > 5)
            ensures(lambda n: 0 <= n <= times)
        raise NotImplementedError


class Clock(Capability, Protocol):
    def now(self) -> int:
        if SPEC:
            ensures(lambda t: t >= 0)
        raise NotImplementedError

    @mutating
    def tick(self, by: int) -> int:
        if SPEC:
            requires(by > 0)
            ensures(lambda t: t >= by)
        raise NotImplementedError


@dataclass(slots=True)
class Log:
    lines: list[str]
    size: int = 0

    async def fetch(self, http: Http, url: str) -> int:
        if SPEC:
            requires(url.startswith("h"))
            raises(Down)
            ensures(lambda r: r >= self.size)
        body = await http.get(url)
        return len(body) + self.size

    @mutating
    async def record(self, http: Http, url: str) -> None:
        if SPEC:
            requires(url.startswith("h"))
            raises(Down, then=self.lines == old(self.lines))
            ensures(len(self.lines) == len(old(self.lines)) + 1 and self.size == old(self.size))
        body = await http.get(url)
        self.lines.append(body)


def elapsed(clock: Clock) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    start = clock.now()
    end = clock.now()
    return max(end - start, 0)


def ticks(clock: Mut[Clock], n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r >= n)
    total = 0
    for i in range(n):
        if SPEC:
            invariant(total >= i)
        t = clock.tick(1)
        total += t
    return total


async def size(http: Http, url: str) -> int:
    if SPEC:
        requires(url.startswith("h"))
        raises(Down)
        ensures(lambda n: n >= 0)
    body = await http.get(url)
    return len(body)


async def put(http: Http, url: str, log: Mut[list[int]]) -> None:
    if SPEC:
        requires(url.startswith("h"))
        raises(Down, then=log == old(log))
        ensures(len(log) == len(old(log)) + 1 and log[:len(old(log))] == old(log))
    n = await size(http, url)
    log.append(n)


async def put_both(http: Http, a: Mut[list[int]], b: Mut[list[int]]) -> None:
    if SPEC:
        raises(Down, then=len(a) <= len(old(a)) + 1 and len(b) <= len(old(b)) + 1)
        ensures(len(a) == len(old(a)) + 1 and len(b) == len(old(b)) + 1)
    await gather(put(http, "h1", a), put(http, "h2", b))


async def put_and_count(http: Http, log: Mut[list[int]]) -> int:
    """The length is an argument, so it is the one from before the calls."""
    if SPEC:
        raises(Down)
        ensures(lambda r: r == len(old(log)) + 1)
    _, n = await gather(put(http, "h", log), plus(len(log), 1))
    return n


async def put_rows(http: Http, rows: Mut[list[list[int]]], i: int, j: int) -> None:
    if SPEC:
        requires(0 <= i < len(rows) and 0 <= j < len(rows) and i != j)
        raises(Down, then=len(rows) == len(old(rows)))
        ensures(len(rows[i]) == len(old(rows)[i]) + 1 and len(rows[j]) == len(old(rows)[j]) + 1)
    await gather(put(http, "h1", rows[i]), put(http, "h2", rows[j]))


async def heads(http: Http, times: int) -> int:
    if SPEC:
        requires(times >= 1)
        raises(Late, times > 5)
        ensures(lambda r: 0 <= r <= times + 1)
    a, b = await gather(http.head("a", times), http.head("b"))
    return a + b


async def all_sizes(http: Http, urls: list[str]) -> list[int]:
    if SPEC:
        raises(Down)
        ensures(lambda r: len(r) <= len(urls) and all(n >= 0 for n in r))
    return await gather_all((size(http, u) for u in urls if u.startswith("h")), limit=3)


async def total(http: Http, urls: tuple[str, ...], limit: int | None) -> int:
    if SPEC:
        requires(all(u.startswith("h") for u in urls) and (limit is None or limit > 0))
        raises(Down)
        ensures(lambda r: r >= 0)
    sizes = await gather_all((size(http, u) for u in urls), limit=limit)
    return sum(sizes)


async def plus(a: int, b: int) -> int:
    if SPEC:
        ensures(lambda r: r == a + b)
    return a + b


async def ranked(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs) and all(r[i] == xs[i] + i for i in range(len(xs))))
    return await gather_all(plus(x, i) for i, x in enumerate(xs))


async def ones(n: int) -> list[int]:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == [1] * n)
    return await gather_all(plus(0, 1) for _ in range(n))


async def head_of(row: list[int], other: list[int]) -> int:
    if SPEC:
        requires(len(row) > 0)
        ensures(lambda r: r == row[0] + len(other))
    return row[0] + len(other)


async def heads_of(rows: list[list[int]], other: list[int]) -> list[int]:
    if SPEC:
        requires(all(len(r) > 0 for r in rows))
        ensures(lambda r: r == [row[0] + len(other) for row in rows])
    return await gather_all(head_of(row, other) for row in rows)


async def checked(x: int) -> int:
    if SPEC:
        raises(Late, x < 0)
        ensures(lambda r: r == x)
    if x < 0:
        raise Late
    return x


async def all_checked(xs: list[int]) -> list[int]:
    if SPEC:
        raises(Late, any(x < 0 for x in xs))
        ensures(lambda r: r == xs)
    return await gather_all(checked(x) for x in xs)


async def nested(a: int, b: int, c: int) -> tuple[tuple[int, int], int]:
    if SPEC:
        ensures(lambda r: r == ((a + 1, b + 1), c + 1))
    return await gather(gather(plus(a, 1), plus(b, 1)), plus(c, 1))


async def with_default(http: Http, xs: list[int]) -> tuple[int, list[int]]:
    if SPEC:
        requires(all(x >= 0 for x in xs))
        ensures(lambda r: r[0] >= -1 and r[1] == xs)
    try:
        pair = await gather(size(http, "h"), gather_all(checked(x) for x in xs))
    except Down:
        return -1, clone(xs)
    return pair


async def retry(http: Http, times: int) -> int:
    if SPEC:
        requires(times >= 0)
        decreases(times)
        raises(Down)
        ensures(lambda n: n >= 0)
    try:
        return await size(http, "h")
    except Down:
        if times == 0:
            raise
        return await retry(http, times - 1)


async def poll(http: Http, clock: Clock, deadline: int) -> bool:
    if SPEC:
        requires(deadline >= 0)
        raises(Down)
    for _ in range(deadline):
        body = await http.get("h")
        now = clock.now()
        if body == "done" or now > deadline:
            return body == "done"
    return False


async def record_two(http: Http, first: Mut[Log], second: Mut[Log]) -> None:
    if SPEC:
        raises(Down, then=first.size == old(first.size) and second.size == old(second.size))
        ensures(len(first.lines) == len(old(first.lines)) + 1 and second.size == old(second.size))
    await gather(first.record(http, "h1"), second.record(http, "h2"))


async def fetch_all(http: Http, log: Log, urls: list[str]) -> list[int]:
    if SPEC:
        requires(all(u.startswith("h") for u in urls))
        raises(Down)
        ensures(lambda r: len(r) == len(urls) and all(n >= log.size for n in r))
    return await gather_all(log.fetch(http, u) for u in urls)


@dataclass(frozen=True, slots=True)
class Page:
    size: int

    @staticmethod
    async def blank(size: int) -> Page:
        if SPEC:
            ensures(lambda r: r.size == size)
        return Page(size)


async def blanks(sizes: tuple[int, ...]) -> list[Page]:
    if SPEC:
        ensures(lambda r: [p.size for p in r] == list(sizes))
    return await gather_all(Page.blank(n) for n in sizes)
