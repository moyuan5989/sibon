# sibon: 2027
"""Texts: every function is proved."""
from sibon import SPEC, ensures, invariant, requires


def padded(text: str, width: int) -> str:
    if SPEC:
        ensures(lambda r: len(r) == max(width, len(text)))
        ensures(lambda r: r.startswith(text))
    return text + " " * (width - len(text))


def repeated(text: str, n: int) -> str:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: len(r) == n * len(text))
    return text * n


def every_other(xs: tuple[int, ...], n: int, i: int) -> int:
    if SPEC:
        requires(n > 0 and 0 <= i < len(xs))
        ensures(lambda r: r == xs[i])
    return (xs * n)[i]


def digit(c: str) -> int:
    if SPEC:
        requires(len(c) == 1 and "0" <= c <= "9")
        ensures(lambda r: r == ord(c) - ord("0"))
    return int(c)


def number(text: str) -> int:
    if SPEC:
        requires(0 < len(text) < 100 and all("0" <= c <= "9" for c in text))
        ensures(lambda r: r >= 0)
    return int(text)


def digit_sum(text: str) -> int:
    if SPEC:
        requires(all("0" <= c <= "9" for c in text))
        ensures(lambda r: r >= 0)
    total = 0
    for c in text:
        if SPEC:
            invariant(total >= 0)
        total += int(c)
    return total


def vowels(s: str) -> int:
    if SPEC:
        ensures(lambda r: 0 <= r <= len(s) and r == len([c for c in s if c in "aeiou"]))
    return sum(1 for c in s if c in "aeiou")


def columns(text: str, width: int) -> str:
    if SPEC:
        requires(-100 <= width <= 100)
        ensures(lambda r: len(r) == 4 * max(width, len(text)))
    return text.ljust(width) + text.rjust(width, ".") + text.center(width, "·") + text.zfill(width)


def parts(text: str, sep: str) -> str:
    if SPEC:
        requires(sep != "")
        ensures(lambda r: r == text + text)
    a, b, c = text.partition(sep)
    x, y, z = text.rpartition(sep)
    return (a + b + c) + (x + y + z)


def search(text: str, start: int, end: int) -> int:
    if SPEC:
        requires(0 <= start <= end)
        ensures(lambda r: r == -1 or start <= r < end and r < len(text))
    try:
        if text.startswith("/", start, end) or text.endswith("/", start, end):
            return text.index("/", start, end)
        return text.rindex("/", start, end)
    except ValueError:
        return -1


def matches(text: str, start: int, end: int) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    return text.count(".", start, end) if text.find(".", start, end) >= 0 else 0


def lines(text: str) -> int:
    if SPEC:
        ensures(lambda r: r >= 1)
    return len(text.splitlines()) + len(text.rsplit(":", 1))


def kinds(text: str) -> bool:
    if SPEC:
        ensures(lambda r: text != "" or r)
    return text.isascii() and not (text.isnumeric() or text.isdecimal() or text.isidentifier())


def spelling(text: str) -> str:
    if SPEC:
        ensures(lambda r: r == text.capitalize().title().swapcase().casefold())
    return text.capitalize().title().swapcase().casefold()


def backwards(text: str, xs: list[int]) -> str:
    if SPEC:
        ensures(lambda r: len(r) == len(text))
    assert xs[::-1] == list(reversed(xs))
    return text[::-1]


def show(text: str, n: int) -> str:
    if SPEC:
        requires(-10000 <= n <= 10000)
        ensures(lambda r: r.startswith(str(n)))
    return f"{n:d} {n:+06,} {n:_} {n:x} {n:X} {n:o} {n:b} {text:·^8.4}"


def copies(x: int, n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == x * n)
    total = sum((x,) * n)
    assert total == sum([x] * n)
    return total


def without(text: str, unwanted: str) -> str:
    if SPEC:
        ensures(lambda r: all(c in text and c not in unwanted for c in r))
        ensures(lambda r: all(c in unwanted or c in r for c in text))
    kept = ""
    for c in text:
        if c not in unwanted:
            kept += c
    return kept


def typed(letters: list[str], more: str) -> str:
    if SPEC:
        requires(all(len(c) == 1 for c in letters))
        ensures(lambda r: len(r) == len(letters) + len(more) and r.endswith(more))
        ensures(lambda r: all(r[i] == letters[i] for i in range(len(letters))))
    return "".join(letters) + "".join(list(more))


def rest_of(words: list[str], n: int) -> str:
    if SPEC:
        requires(0 <= n <= len(words))
        ensures(lambda r: "".join(words[:n]) + r == "".join(words))
    return "".join(words[n:])
