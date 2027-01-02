# sibon: 2027
from sibon import SPEC, ensures


def both(a: list[int], b: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == a + b and len(r) == len(a) + len(b))
    return [*a, *b]


def copied(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == xs)
    return [*xs]


def total(xs: list[int], x: int) -> int:
    if SPEC:
        ensures(lambda r: r == sum(xs) + x)
    return sum([*xs, x])


def split(row: tuple[int, str, int, str]) -> tuple[tuple[int, str], tuple[int, str]]:
    return row[:2], row[2:]


def ordered(table: dict[str, tuple[str, int, int]]) -> list[str]:
    return sorted(table, key=lambda k: table[k][1:])


def swap(pair: tuple[int, int]) -> tuple[int, int]:
    a, b = *pair[1:], pair[0]
    return a, b


def texts(name: str) -> list[str]:
    if SPEC:
        ensures(lambda r: len(r) == len(name) + 1)
    return ["-", *name]


def counted(n: int) -> list[int]:
    return [*range(n), *reversed([1, 2])]


def best(xs: list[tuple[int, int, str]]) -> tuple[int, int]:
    top = (0, 0)
    for x in xs:
        if x[:2] > top:
            top = x[:2]
    return top


def options(quick: bool) -> dict[str, int]:
    base = {"a": 1, "b": 2}
    return {"c": 0, **base, "a": 5, **({"q": 1} if quick else {})}


def either(a: dict[str, int], b: dict[str, int], c: bool) -> dict[str, int]:
    return {**(a if c else b)}


def either_set(a: set[int], b: set[int], c: bool) -> set[int]:
    return {*(a if c else b)}


def either_set_or(a: set[int], c: bool) -> set[int]:
    return {*(a if c else set()), 1}


def changed(a: list[int], b: list[int], c: bool) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(a if c else b) + 1)
    r = [*(a if c else b)]
    r.append(1)
    return r
