# adder: 2027
# id: AH2
# title: a lambda inside the gather_all generator captures the generator's variable
# source: docs/research/06_async_review.md AH2
# cause: non-name-reference
# stage: L0
# expect: S134
# fix: DESIGN 4.3 and 4.9, advancing a comprehension variable is a rebinding; the capture is rejected
# run: histogram(http, "https://abba/", ("a", "b", "t"))
# cpython: [2, 2, 2]
# model: [2, 3, 2]
from collections.abc import Callable
from typing import Protocol

from adder import Capability
from adder.aio import gather_all


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        raise NotImplementedError


async def count_if(http: Http, url: str, keep: Callable[[str], bool]) -> int:
    body = await http.get(url)
    return sum(1 for c in body if keep(c))


async def histogram(http: Http, url: str, letters: tuple[str, ...]) -> list[int]:
    return await gather_all((count_if(http, url, lambda c: c == letter) for letter in letters))
