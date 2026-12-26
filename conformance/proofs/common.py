# adder: 2027
"""Constructs of everyday programs: every function is proved."""
from typing import Annotated

from annotated_types import Ge, MinLen

from adder import SPEC, Mut, decreases, ensures, implies, invariant, old, raises, requires

type Cents = Annotated[int, Ge(0)]

READ = 4
WRITE = 2
LIMIT: Cents = 500


def total(prices: tuple[Cents, ...]) -> Cents:
    amount: Cents = 0
    for price in prices:
        amount += price
    return min(amount, LIMIT)


def last_of(first: int, more: list[int]) -> int:
    xs: Annotated[list[int], MinLen(1)] = [first]
    xs.extend(more)
    return xs[-1]


def evens(n: int) -> list[int]:
    if SPEC:
        ensures(lambda r: all(x % 2 == 0 and 0 <= x < n for x in r))
    return [i for i in range(0, n, 2)]


def countdown(n: int) -> list[int]:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: len(r) == n and all(r[i] == n - i for i in range(n)))
    return list(range(n, 0, -1))


def every(xs: list[int], step: int) -> list[int]:
    if SPEC:
        raises(ValueError, step == 0)
        ensures(lambda r: all(x in xs for x in r))
    found: list[int] = []
    for i in range(0, len(xs), step):
        if SPEC:
            invariant(all(x in xs for x in found))
        found.append(xs[i])
    return found


def flat(rows: list[list[int]]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(x in r for row in rows for x in row))
        ensures(lambda r: all(any(x in row for row in rows) for x in r))
    return [x for row in rows for x in row]


def rising_pairs(xs: list[int], ys: list[int]) -> list[tuple[int, int]]:
    if SPEC:
        ensures(lambda r: all(p[0] < p[1] and p[0] in xs and p[1] in ys for p in r))
    return [(x, y) for x in xs for y in ys if x < y]


def owners(groups: dict[str, list[str]]) -> dict[str, str]:
    if SPEC:
        ensures(lambda r: all(any(user in users for users in groups.values()) for user in r))
    return {user: name for name, users in groups.items() for user in users}


def triples(xs: list[int]) -> list[tuple[int, int, int]]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs))
        ensures(lambda r: all(r[i] == (i, xs[i], xs[len(xs) - 1 - i]) for i in range(len(xs))))
    return [(i, x, y) for i, x, y in zip(range(len(xs)), xs, reversed(xs), strict=True)]


def dot(xs: list[int], ys: list[int]) -> int:
    if SPEC:
        requires(len(xs) == len(ys))
        ensures(lambda r: r >= 0)
    amount: Cents = 0
    for i, x, y in zip(range(len(xs)), xs, ys, strict=True):
        amount += i * max(x, 0) + abs(y)
    return amount


def may_read(mode: int) -> bool:
    if SPEC:
        ensures(lambda r: r == (mode // 4 % 2 == 1))
    return mode & READ != 0


def granted(mode: int) -> int:
    if SPEC:
        ensures(lambda r: r & WRITE == WRITE and may_read(r) == may_read(mode))
    return mode | WRITE


def revoked(mode: int) -> int:
    if SPEC:
        ensures(lambda r: r & WRITE == 0 and may_read(r) == may_read(mode))
    return mode & ~WRITE


def packed(high: int, low: int) -> int:
    if SPEC:
        requires(0 <= low < 256)
        ensures(lambda r: r >> 8 == high and r & 0xFF == low)
    return high << 8 | low


def common_bits(a: int, b: int) -> int:
    if SPEC:
        requires(a >= 0 and b >= 0)
        ensures(lambda r: 0 <= r <= a and r <= b)
    return a & b


def size_of(level: int) -> int:
    if SPEC:
        requires(level >= 0)
        ensures(lambda r: r > level)
    return 1 << level


def domain(address: str) -> str:
    if SPEC:
        raises(ValueError, "@" not in address)
        ensures(lambda r: len(r) < len(address))
    return address[address.index("@") + 1:]


def after(text: str, mark: str) -> str:
    if SPEC:
        ensures(lambda r: implies(mark not in text, r == ""))
    at = text.find(mark)
    return "" if at < 0 else text[at + len(mark):]


def first_field(row: str) -> str:
    if SPEC:
        ensures(lambda r: implies("," not in row, r == row))
    return row.split(",")[0]


def listed(words: list[str]) -> str:
    if SPEC:
        ensures(lambda r: r == ", ".join(words))
    text = ""
    for i, word in enumerate(words):
        if SPEC:
            invariant(text == ", ".join(words[:i]))
        text = word if i == 0 else text + ", " + word
    return text


def stem(name: str) -> str:
    if SPEC:
        ensures(lambda r: implies(name.endswith(".py"), r + ".py" == name))
    return name.removesuffix(".py")


def is_word(text: str) -> bool:
    if SPEC:
        ensures(lambda r: implies(r, len(text) > 0))
    return text.strip() != "" and text.isalpha()


def cleaned(text: str) -> str:
    if SPEC:
        ensures(lambda r: implies("-" not in text, r == text))
    return text.replace("-", "")


def drain(queue: Mut[list[int]]) -> int:
    if SPEC:
        ensures(lambda r: r == len(old(queue)) and len(queue) == 0)
    count = 0
    while len(queue) > 0:
        if SPEC:
            decreases(queue)
            invariant(count + len(queue) == len(old(queue)))
        queue.pop(0)
        count += 1
    return count
