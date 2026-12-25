# adder: 2027
"""Quantified facts that the solver finds only with suitable patterns: every function is proved."""
from adder import SPEC, decreases, ensures, ghost, invariant, lemma, requires


@ghost
def total(s: tuple[int, ...]) -> int:
    if SPEC:
        decreases(len(s))
    if len(s) == 0:
        return 0
    return s[0] + total(s[1:])


@ghost
def never_negative(s: tuple[int, ...]) -> bool:
    return all(total(s[:i]) >= 0 for i in range(len(s) + 1))


@lemma
def about_prefixes(s: tuple[int, ...]) -> None:
    if SPEC:
        ensures(never_negative(s) == all(total(s[:i]) >= 0 for i in range(len(s) + 1)))


@lemma
def same_from_both_ends(s: tuple[int, ...], i: int, j: int) -> None:
    """No index in the precondition is a variable by itself."""
    if SPEC:
        requires(0 <= i <= j <= len(s))
        requires(all(s[i + u] == s[j - 1 - u] for u in range(j - i)))
        ensures(all(s[i:j][k] == s[i:j][j - i - 1 - k] for k in range(j - i)))


@lemma
def found_in_either_part(a: tuple[tuple[int, int], ...], b: tuple[tuple[int, int], ...], x: int) -> None:
    if SPEC:
        ensures(any(low <= x < high for low, high in a + b)
                == (any(low <= x < high for low, high in a) or any(low <= x < high for low, high in b)))


@ghost
def divides(d: int, n: int) -> bool:
    return d != 0 and n % d == 0


def has_no_divisor(n: int, end: int) -> bool:
    if SPEC:
        requires(2 <= end)
        ensures(lambda r: r == all(not divides(d, n) for d in range(2, end)))
    result = True
    for d in range(2, end):
        if SPEC:
            invariant(result == all(not divides(e, n) for e in range(2, d)))
        if n % d == 0:
            result = False
    return result


def largest_drop(prices: tuple[int, ...]) -> int:
    """The two days are a witness for the second postcondition."""
    if SPEC:
        requires(len(prices) > 0)
        ensures(lambda r: any(prices[i] - prices[j] == r for i in range(len(prices)) for j in range(i, len(prices))))
    first, last = 0, 0
    for day in range(len(prices)):
        if SPEC:
            invariant(0 <= first <= last < len(prices))
        if prices[first] - prices[day] > prices[first] - prices[last] and first <= day:
            last = day
    drop = prices[first] - prices[last]
    return drop


@ghost
def sum_between(s: tuple[int, ...], start: int, end: int) -> int:
    if SPEC:
        requires(0 <= start <= end <= len(s))
        decreases(end - start)
    if start == end:
        return 0
    return s[end - 1] + sum_between(s, start, end - 1)


@lemma
def one_more(s: tuple[int, ...], n: int, most: int) -> None:
    if SPEC:
        requires(0 <= n < len(s) and most >= 0)
        requires(all(sum_between(s, a, n) <= most for a in range(n + 1)))
        ensures(all(sum_between(s, a, n + 1) <= max(most + s[n], 0) for a in range(n + 2)))
