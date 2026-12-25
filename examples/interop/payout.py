# adder: 2027
"""Read JSON with the standard library, and prove what happens to the money.

`read_request` calls a library, so it is trusted: its contract is an assumption, which `adder test --run-trusted` tests.
`split` is proved. `main.py` is ordinary Python that calls both.
"""
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge, MinLen

from adder import SPEC, done, ensures, invariant, raises, requires, trusted

EXAMPLE = '{"cents": 5, "shares": {"a": 1, "b": 2}}'


@dataclass(frozen=True, slots=True)
class Share:
    name: str
    weight: Annotated[int, Ge(1)]


@dataclass(frozen=True, slots=True)
class Request:
    cents: Annotated[int, Ge(0)]
    shares: Annotated[tuple[Share, ...], MinLen(1)]


@trusted
def read_request(text: str) -> Request:
    if SPEC:
        raises(ValueError)
    import json
    try:
        data = json.loads(text)
        cents, weights = data["cents"], data["shares"]
        if type(cents) is int and cents >= 0 and weights and all(type(w) is int and w >= 1 for w in weights.values()):
            return Request(cents, tuple(Share(name, w) for name, w in weights.items()))
    except (AttributeError, KeyError, TypeError):
        pass                                    # valid JSON of another shape
    raise ValueError("expected cents >= 0 and at least one share with a weight >= 1")


def weight(shares: tuple[Share, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(s.weight for s in shares) and r >= len(shares))
    total = 0
    for share in shares:
        if SPEC:
            invariant(total == sum(s.weight for s in done(shares)) and total >= len(done(shares)))
        total += share.weight
    return total


def split(cents: int, shares: tuple[Share, ...]) -> tuple[int, ...]:
    """Divide an amount in proportion to the weights. Nothing is lost, and nobody is off by a whole cent."""
    if SPEC:
        requires(cents >= 0 and len(shares) >= 1)
        ensures(lambda r: len(r) == len(shares) and sum(r) == cents)
        ensures(lambda r: all(
            -weight(shares) < r[i] * weight(shares) - cents * shares[i].weight < weight(shares) for i in range(len(shares))))
    total = weight(shares)
    parts: list[int] = []
    seen = 0
    paid = 0
    for share in shares:
        if SPEC:
            invariant(seen == sum(s.weight for s in done(shares)) and len(parts) == len(done(shares)))
            invariant(paid == sum(parts) and paid == cents * seen // total)
            invariant(all(-total < parts[i] * total - cents * shares[i].weight < total for i in range(len(parts))))
        seen += share.weight
        due = cents * seen // total
        parts.append(due - paid)
        paid = due
    return tuple(parts)
