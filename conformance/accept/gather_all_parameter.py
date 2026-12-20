# adder: 2027
# id: fix-AH2
# title: pass the generator's variable as a parameter instead of capturing it
# run: histogram(http, "https://abba/", ("a", "b", "t"))
# cpython: [2, 3, 2]
# model: [2, 3, 2]
from typing import Protocol

from adder import Capability
from adder.aio import gather_all


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        raise NotImplementedError


async def count_char(http: Http, url: str, letter: str) -> int:
    body = await http.get(url)
    return sum(1 for c in body if c == letter)


async def histogram(http: Http, url: str, letters: tuple[str, ...]) -> list[int]:
    return await gather_all((count_char(http, url, letter) for letter in letters))
