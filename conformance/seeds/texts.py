# sibon: 2027
"""Text operations, formatting and copies."""


def cases(s: str) -> list[str]:
    return [s.capitalize(), s.title(), s.swapcase(), s.casefold(), s[::-1]]


def kinds(s: str) -> list[bool]:
    return [s.isascii(), s.isdecimal(), s.isnumeric(), s.isidentifier()]


def pad(s: str, n: int) -> list[str]:
    return [s.ljust(n, "."), s.rjust(n, "ß"), s.center(n, "İ"), s.zfill(n)]


def parts(s: str, sep: str) -> tuple[str, str, str]:
    return s.partition(sep) if len(s) > 1 else s.rpartition(sep)


def lines(s: str) -> list[str]:
    return s.splitlines() + s.rsplit() + s.rsplit(",", 1)


def matches(s: str, t: str, a: int, b: int) -> tuple[int, int, int, bool, bool]:
    return s.find(t, a, b), s.rfind(t, a, b), s.count(t, a, b), s.startswith(t, a, b), s.endswith(t, a, b)


def positions(s: str, t: str, a: int, b: int) -> tuple[int, int]:
    return s.index(t, a, b), s.rindex(t, a, b)


def fields(s: str, n: int) -> str:
    return f"{n:d}{n:+08,d}{n:_}{n:x}{n:X}{n:b}{n:o}{n:*>9}{s:ß^7.3}{s:<5}"


def copies(xs: list[int], x: int, n: int) -> tuple[list[int], int, int]:
    return xs[::-1], sum([x] * n), sum((x,) * n)
