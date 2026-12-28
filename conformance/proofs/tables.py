# sibon: 2027
"""Lists and dictionaries of the module, which nothing changes."""
from collections.abc import Mapping, Sequence
from enum import Enum
from typing import Final

from sibon import SPEC, ensures, raises, requires


class Size(Enum):
    S = "s"
    M = "m"


PRICES = {"tea": 3, "cake": 5}
SIZES: Final[Mapping[Size, int]] = {Size.S: 1, Size.M: 2}
RATES: dict[str, tuple[int, int]] = {"de": (19, 7), "fr": (20, 5)}
STEPS: Final = [1, 2, 5]
WEEK: Sequence[str] = ("mon", "tue")
LIMIT: Final[int] = 10
NOTHING: dict[str, int] = {}


def price(name: str, size: Size) -> int:
    if SPEC:
        raises(KeyError, name not in PRICES)
        ensures(lambda r: r == PRICES[name] * SIZES[size])
        ensures(lambda r: 3 <= r <= LIMIT)
    return PRICES[name] * SIZES[size]


def total(names: list[str]) -> int:
    if SPEC:
        requires(all(n in PRICES for n in names))
        ensures(lambda r: r == sum(PRICES[n] for n in names))
    t = 0
    for n in names:
        t += PRICES[n]
    return t


def vat(country: str) -> int:
    if SPEC:
        ensures(lambda r: r in (0, 19, 20))
    return RATES[country][0] if country in RATES else 0


def look(d: Mapping[str, int], k: str) -> int:
    if SPEC:
        ensures(lambda r: r == d.get(k, 0))
    return d.get(k, 0)


def use() -> int:
    if SPEC:
        ensures(lambda r: r == 11)
    return look(PRICES, "tea") + sum(STEPS) + look(NOTHING, "a")


def copy() -> dict[str, int]:
    if SPEC:
        ensures(lambda r: r == dict(PRICES) | {"pie": 4})
    d = dict(PRICES)
    d["pie"] = 4
    return d


def number(s: str) -> int | None:
    if SPEC:
        ensures(lambda r: r is None or r >= 0)
    if s.isdecimal() and len(s) < 10:
        return int(s)
    if len(s) < 5 and s.isascii() and s.isdigit():
        return int(s)
    return None


def pick(flag: bool) -> int:
    return len(PRICES if flag else NOTHING)
