# adder: 2027
"""An agent tool. Its only authority is what its parameters hand it: here, one HTTP capability."""
from typing import Annotated, Protocol

from annotated_types import Ge

from adder import SPEC, Capability, ensures, raises, requires


class HttpError(Exception):
    pass


class BadResponse(Exception):
    pass


class Http(Capability, Protocol):
    """A capability. Every method is an effect: two calls with the same URL may return different
    bodies. `get` is not `mutating` because its contract speaks only about one call."""

    def get(self, url: str) -> str:
        if SPEC:
            requires(url.startswith("https://"))
            raises(HttpError)
        raise NotImplementedError               # a declaration: implementations live outside Adder


def is_sku(text: str) -> bool:
    return 1 <= len(text) <= 16 and all("0" <= c <= "9" or "A" <= c <= "Z" for c in text)


def fetch_price(http: Http, sku: str) -> Annotated[int, Ge(0)]:
    """No ambient authority: this function cannot open files, read the clock or reach any
    host except through `http`, and it can only raise what it declares."""
    if SPEC:
        requires(is_sku(sku))
        raises(HttpError)
        raises(BadResponse)
        ensures(lambda cents: cents <= 100_000_000)
    body = http.get("https://prices.internal/v1/" + sku)
    if not (1 <= len(body) <= 9 and all("0" <= c <= "9" for c in body)):
        raise BadResponse
    cents = int(body)                           # cannot raise: body is 1 to 9 ASCII digits
    if cents > 100_000_000:
        raise BadResponse
    return cents
