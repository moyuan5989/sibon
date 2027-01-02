# sibon: 2027
"""Stars in displays, and slices of tuples with a fixed length."""
from sibon import SPEC, ensures


def around(a: list[int], b: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: r[0] == 1 and r[-1] == 2 and sum(r) == 3 + sum(a) + sum(b))
    return [1, *a, *b, 2]


def key(name: str, pair: tuple[int, int]) -> tuple[str, int, int]:
    if SPEC:
        ensures(lambda r: r[1:] == pair and r[:1] == (name,) and r[::-1] == (pair[1], pair[0], name))
    return (name, *pair)


def longer(xs: tuple[int, ...]) -> tuple[int, ...]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs) + 2 and r[1:-1] == xs)
    return 0, *xs, 9


def with_price(prices: dict[str, int], name: str, price: int) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: r[name] == price and all(r[k] == prices[k] for k in prices if k != name))
    return {**prices, name: price}


def merged(a: dict[str, int], b: dict[str, int]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: all(r[k] == b[k] for k in b) and all(k in r for k in a))
    return {**a, **b}


def elements(a: set[int], b: list[int]) -> set[int]:
    if SPEC:
        ensures(lambda r: 3 in r and all(x in r for x in a) and all(x in r for x in b))
    return {*a, 3, *b}


def is_there(x: int, xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: r == (x == 0 or x in xs))
    return x in [0, *xs]


def rows(table: list[tuple[str, int, int]]) -> list[tuple[int, int]]:
    if SPEC:
        ensures(lambda r: all(r[i] == (table[i][1], table[i][2]) for i in range(len(table))))
    return [row[1:] for row in table]


def maybe(xs: list[int], quick: bool) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs) + (1 if quick else 0))
    return [*xs, *([0] if quick else [])]


def either_list(a: list[int], b: list[int], c: bool) -> list[int]:
    if SPEC:
        ensures(lambda r: r == (a if c else b))
    return [*(a if c else b)]
