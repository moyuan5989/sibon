# adder: 2027
"""Loops: invariants and termination measures sit in an `if SPEC:` block at the loop head."""
from adder import SPEC, decreases, done, ensures, invariant, requires


def is_sorted(xs: tuple[int, ...]) -> bool:
    """A loop-free pure function is a definition: contracts and proofs may unfold it."""
    return all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))


def lower_bound(xs: tuple[int, ...], target: int) -> int:
    if SPEC:
        requires(is_sorted(xs))
        ensures(lambda r: 0 <= r <= len(xs))
        ensures(lambda r: all(x < target for x in xs[:r]))
        ensures(lambda r: all(x >= target for x in xs[r:]))
    lo, hi = 0, len(xs)
    while lo < hi:
        if SPEC:
            invariant(0 <= lo <= hi <= len(xs))
            invariant(all(x < target for x in xs[:lo]))
            invariant(all(x >= target for x in xs[hi:]))
            decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    return lo


def total(xs: tuple[int, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(xs))
    acc = 0
    for x in xs:                                # a `for` loop needs no termination measure
        if SPEC:
            invariant(acc == sum(done(xs)))     # done(xs): the elements already consumed
        acc += x
    return acc


def average(xs: tuple[int, ...]) -> int:
    """With no contract at all, this function is rejected: `// len(xs)` can raise
    ZeroDivisionError. The author must rule the case out, handle it, or declare it."""
    if SPEC:
        requires(len(xs) > 0)
    return total(xs) // len(xs)
