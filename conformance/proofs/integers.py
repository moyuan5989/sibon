# sibon: 2027
"""Integers: every function is proved."""
from typing import Annotated

from annotated_types import Ge, Le, Lt

from sibon import SPEC, decreases, ensures, ghost, implies, invariant, lemma, raises, requires

LIMIT = 100
WIDTH = LIMIT // 7 + 1

type Natural = Annotated[int, Ge(0)]
type Percent = Annotated[int, Ge(0), Le(LIMIT)]


def clamp(x: int, low: int, high: int) -> int:
    if SPEC:
        requires(low <= high)
        ensures(lambda r: low <= r <= high)
        ensures(lambda r: implies(low <= x <= high, r == x))
    return max(low, min(x, high))


def floor_mod(a: int, b: int) -> int:
    if SPEC:
        requires(b != 0)
        ensures(lambda r: (0 <= r < b) if b > 0 else (b < r <= 0))
        ensures(lambda r: a == (a // b) * b + r)
    return a % b


def share(total: Natural, percent: Percent) -> Natural:
    if SPEC:
        ensures(lambda r: r <= total)
    return total * percent // LIMIT


def columns(n: Annotated[int, Ge(0), Lt(50)]) -> int:
    if SPEC:
        ensures(lambda r: r >= 15)
    return WIDTH + n


def triangle(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r >= n)
        decreases(n)
    return 0 if n == 0 else n + triangle(n - 1)


@lemma
def triangle_formula(n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(2 * triangle(n) == n * (n + 1))
        decreases(n)
    if n > 0:
        triangle_formula(n - 1)


def triangle_fast(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == triangle(n))
    if SPEC:
        triangle_formula(n)
    return n * (n + 1) // 2


def gcd(a: int, b: int) -> int:
    if SPEC:
        requires(a >= 0 and b >= 0)
        requires(a + b > 0)
        ensures(lambda r: r > 0)
        decreases(b)
    return a if b == 0 else gcd(b, a % b)


def is_even(n: int) -> bool:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == (n % 2 == 0))
        decreases(n)
    return True if n == 0 else is_odd(n - 1)


def is_odd(n: int) -> bool:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == (n % 2 == 1))
        decreases(n)
    return False if n == 0 else is_even(n - 1)


def digits(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r >= 1)
    count = 1
    while n >= 10:
        if SPEC:
            invariant(count >= 1)
            decreases(n)
        n //= 10
        count += 1
    return count


def ratio(a: int, b: int) -> int:
    if SPEC:
        raises(ZeroDivisionError, b == 0)
        ensures(lambda r: implies(a >= 0 and b > 0, r >= 0))
    return a // b


def ratio_or(a: int, b: int, default: int) -> int:
    if SPEC:
        ensures(lambda r: r == (default if b == 0 else a // b))
    try:
        return ratio(a, b)
    except ZeroDivisionError:
        return default


def power(base: int, n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: implies(base == 0 and n > 0, r == 0))
        decreases(n)
    if n == 0:
        return 1
    return base * power(base, n - 1)


def binary_length(n: int) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
        decreases(n)
    return 0 if n <= 0 else 1 + binary_length(n // 2)


def count_down(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == 0)
    while True:
        if SPEC:
            invariant(n >= 0)
            decreases(n)
        if n == 0:
            break
        n -= 1
    return n


@ghost
def halves(n: int) -> bool:
    if SPEC:
        requires(n >= 0)
        decreases(n)
    return n == 0 or leaves_one(n - 1)


@ghost
def leaves_one(n: int) -> bool:
    if SPEC:
        requires(n >= 0)
        decreases(n)
    return n != 0 and halves(n - 1)


@lemma
def two_steps(n: int) -> None:
    if SPEC:
        requires(n >= 2)
        ensures(halves(n) == halves(n - 2))


@ghost
def total(xs: tuple[int, ...], start: int) -> int:
    if SPEC:
        requires(0 <= start < len(xs))
        decreases(len(xs) - start)
    return xs[start] if start == len(xs) - 1 else xs[start] + total(xs, start + 1)


@lemma
def total_append(xs: tuple[int, ...], start: int, x: int) -> None:
    if SPEC:
        requires(0 <= start < len(xs))
        ensures(total(xs + (x,), start) == total(xs, start) + x)
        decreases(len(xs) - start)
    if start < len(xs) - 1:
        total_append(xs, start + 1, x)


def in_nanoseconds(seconds: int) -> int:
    if SPEC:
        ensures(lambda r: r == seconds * 1000000000)
    return seconds * 10**9


def receipt_number(n: int) -> str:
    if SPEC:
        requires(0 <= n < 10**9)
        ensures(lambda r: r.startswith("no. "))
    return f"no. {n}"


def any_number_with_digits(n: int) -> str:
    if SPEC:
        requires(abs(n) < 10**4300)
    return str(n)


def start(time: int, width: int) -> int:
    if SPEC:
        requires(width > 0 and time >= 0)
        ensures(lambda r: 0 <= r <= time and r // width * width == r and r % width == 0)
    return time // width * width
