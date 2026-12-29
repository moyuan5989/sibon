# sibon: 2027
"""The same comprehension over the keys, the values and the items of a dictionary."""
from sibon import SPEC, ensures


def late(loans: dict[str, tuple[str, int]], day: int) -> list[str]:
    if SPEC:
        ensures(lambda r: r == [b for b in loans if loans[b][1] < day])
    found: list[str] = []
    for barcode, record in loans.items():
        if record[1] < day:
            found.append(barcode)
    return found


def late_by_day(loans: dict[str, tuple[str, int]], day: int) -> list[tuple[int, str]]:
    if SPEC:
        ensures(lambda r: r == sorted((loans[b][1], b) for b in loans if loans[b][1] < day))
    return sorted((x[1], b) for b, x in loans.items() if x[1] < day)


def count(loans: dict[str, tuple[str, int]], member: str) -> int:
    if SPEC:
        ensures(lambda r: r == sum(1 for b in loans if loans[b][0] == member))
    n = 0
    for record in loans.values():
        if record[0] == member:
            n += 1
    return n


def total(stock: dict[str, int]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(stock.values()))
    return sum(stock[k] for k in stock)


def by_key(stock: dict[str, int], least: int) -> int:
    if SPEC:
        ensures(lambda r: r == sum(n for k, n in stock.items() if n > least and k != ""))
    t = 0
    for k in stock:
        if stock[k] > least and k != "":
            t += stock[k]
    return t


def doubled(stock: dict[str, int]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: r == {k: 2 * stock[k] for k in stock})
    return {k: 2 * n for k, n in stock.items()}


def names(stock: dict[str, int]) -> list[str]:
    if SPEC:
        ensures(lambda r: r == [k for k, _ in stock.items() if k != ""])
    return [k for k in stock if k != ""]


def free(titles: dict[str, str], loans: dict[str, int], title: str) -> list[str]:
    if SPEC:
        ensures(lambda r: r == sorted(b for b in titles if titles[b] == title and b not in loans))
    return sorted(b for b, name in titles.items() if name == title and b not in loans)
