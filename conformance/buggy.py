"""Planted faults: each one should be rejected, and the triage should say why."""
from sibon import SPEC, decreases, ensures, invariant, requires


def is_sorted(xs: tuple[int, ...]) -> bool:
    return all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))


def lower_bound_off_by_one(xs: tuple[int, ...], target: int) -> int:
    """Real bug: `hi = mid - 1` can skip the answer."""
    if SPEC:
        requires(is_sorted(xs))
        ensures(lambda r: 0 <= r <= len(xs))
        ensures(lambda r: all(x < target for x in xs[:r]))
        ensures(lambda r: all(x >= target for x in xs[r:]))
    lo, hi = 0, len(xs)
    while lo < hi:
        if SPEC:
            invariant(0 <= lo <= len(xs) and -1 <= hi <= len(xs))
            invariant(all(x < target for x in xs[:lo]))
            decreases(hi - lo + 1)
        mid = (lo + hi) // 2
        if xs[mid] < target:
            lo = mid + 1
        else:
            hi = mid - 1
    return lo


def lower_bound_weak_invariant(xs: tuple[int, ...], target: int) -> int:
    """Correct code, but one invariant was deleted. The checker has to find it."""
    if SPEC:
        requires(is_sorted(xs))
        ensures(lambda r: 0 <= r <= len(xs))
        ensures(lambda r: all(x >= target for x in xs[r:]))
    lo, hi = 0, len(xs)
    while lo < hi:
        if SPEC:
            invariant(0 <= lo <= hi <= len(xs))
            decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    return lo


def lower_bound_stuck(xs: tuple[int, ...], target: int) -> int:
    """Real bug: `lo = mid` never makes progress when hi == lo + 1."""
    if SPEC:
        requires(is_sorted(xs))
        ensures(lambda r: 0 <= r <= len(xs))
    lo, hi = 0, len(xs)
    while lo < hi:
        if SPEC:
            invariant(0 <= lo <= hi <= len(xs))
            decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] < target:
            lo = mid
        else:
            hi = mid
    return lo


def average(total: int, count: int) -> int:
    return total // count


def last_gap(xs: tuple[int, ...]) -> int:
    return xs[-1] - xs[-2]


def c_style_mod(a: int, b: int) -> int:
    """Wrong belief carried over from C: that a % b has the sign of a."""
    if SPEC:
        requires(b != 0)
        ensures(lambda r: (r >= 0) == (a >= 0))
    return a % b
