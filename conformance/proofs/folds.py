# sibon: 2027
"""Functions with loops in contracts: the loops of two functions are compared, without an invariant. Every function is proved."""
from __future__ import annotations

from sibon import SPEC, ensures


def widest(xs: list[int], k: int) -> int:
    best, last = 0, k
    for x in xs:
        if x > last and x - last > best:
            best = x - last
        last = x
    return best


def widest_again(ys: list[int], k: int) -> int:
    if SPEC:
        ensures(lambda r: r == widest(ys, k))
    other, most = k, 0
    for y in ys:
        step = y - other
        other = y
        if most < step and step > 0:
            most = step
    return most


def first(xs: list[int], k: int) -> int | None:
    seen = 0
    for x in xs:
        seen += x
        if seen > k:
            return x
        if x == 0:
            break
    return None


def first_again(xs: list[int], k: int) -> int | None:
    if SPEC:
        ensures(lambda r: r == first(xs, k))
    seen = 0
    for x in xs:
        if seen + x > k:
            return x
        if x == 0:
            break
        seen = x + seen
    return None


def joined(xs: list[int]) -> list[tuple[int, int]]:
    found: list[tuple[int, int]] = []
    for x in xs:
        if found and found[-1][1] == x:
            found[-1] = found[-1][0], x + 1
        else:
            found.append((x, x + 1))
    return found


def joined_in_order(xs: list[int]) -> list[tuple[int, int]]:
    if SPEC:
        ensures(lambda r: r == joined(sorted(xs)))
    made: list[tuple[int, int]] = []
    for x in sorted(xs):
        if made and made[-1][1] == x:
            made[-1] = made[-1][0], x + 1
        else:
            made.append((x, x + 1))
    return made


def chosen(xs: list[int], k: int) -> list[int]:
    found = [k]
    for x in xs:
        if x < 0:
            continue
        if x > k:
            found.append(x + k)
        elif x == 3:
            found.append(0)
    return found


def chosen_at_once(xs: list[int], k: int) -> list[int]:
    if SPEC:
        ensures(lambda r: r == chosen(xs, k))
    return [k] + [x + k if x > k else 0 for x in xs if x >= 0 and (x > k or x == 3)]


def table(d: dict[int, int]) -> dict[int, int]:
    found: dict[int, int] = {}
    for k, v in d.items():
        if v > 0:
            found[k] = v + 1
    return found


def table_at_once(d: dict[int, int]) -> dict[int, int]:
    if SPEC:
        ensures(lambda r: r == table(d))
    return {k: v + 1 for k, v in d.items() if v > 0}


def count(d: dict[int, int]) -> int:
    n = 0
    for v in d.values():
        if v > 3:
            n += 1
    return n


def count_at_once(d: dict[int, int]) -> int:
    if SPEC:
        ensures(lambda r: r == count(d))
    return len([v for v in d.values() if v > 3])


def total(rows: list[list[int]], k: int) -> int:
    found = k
    for row in rows:
        for x in row:
            if x > k:
                found += x * 2
    return found


def total_by_row(rows: list[list[int]], k: int) -> int:
    if SPEC:
        ensures(lambda r: r == total(rows, k))
    found = k
    for row in rows:
        found += sum(x * 2 for x in row if x > k)
    return found
