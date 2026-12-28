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
