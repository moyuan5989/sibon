# sibon: 2027


def how_many(d: dict[str, list[int]], k: str) -> int:
    return len(d.get(k, []))


def looped(d: dict[str, list[int]], k: str) -> int:
    n = 0
    for x in d.get(k, []):
        n += x
    return n


def maybe_none(d: dict[str, list[int]], k: str) -> int:
    row = d.get(k)
    return 0 if row is None else len(row)


def looked_up(d: dict[str, list[int]], k: str, i: int) -> int:
    row = d.get(k, [])
    return row[i] if 0 <= i < len(row) else 0


def is_in(d: dict[str, set[int]], k: str, x: int) -> bool:
    return x in d.get(k, set())


def inner(d: dict[str, dict[str, int]], a: str, b: str) -> int:
    return d.get(a, {}).get(b, 0)
