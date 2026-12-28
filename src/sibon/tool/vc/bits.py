"""`&` on integers, with as many bits as Python: a negative number has infinitely many ones on the left.

The other operators follow from it: `a | b == a + b - (a & b)` and `a ^ b == a + b - 2 * (a & b)`.
"""
from __future__ import annotations

from sibon.tool.vc.terms import INT, Term, and_, eq, implies, mul, num, value_of, var
from sibon.tool.vc.theory import Theory

MAX_RUNS = 8                                    # of ones in a constant


def _runs(mask: int) -> list[tuple[int, int]]:
    """The lowest bit and the length of each run of ones."""
    found: list[tuple[int, int]] = []
    at = 0
    while mask:
        zeros = (mask & -mask).bit_length() - 1
        mask >>= zeros
        ones = (~mask & mask + 1).bit_length() - 1
        found.append((at + zeros, ones))
        mask >>= ones
        at += zeros + ones
    return found


def _zeros(term: Term) -> int:
    """How many of the lowest bits are zero because the term is a multiple of a constant."""
    factors = [abs(c) for a in term.args if (c := value_of(a))] if term.op == "*" else []
    return max(((c & -c).bit_length() - 1 for c in factors), default=0)


def bit_and(theory: Theory, a: Term, b: Term) -> Term:
    x, y = value_of(a), value_of(b)
    if x is not None and y is not None:
        return num(x & y)
    if x is not None:
        a, b, y = b, a, x
    if y is not None and y < 0:
        return a - bit_and(theory, a, num(~y))
    if y is not None and len(runs := _runs(y)) <= MAX_RUNS:
        total = num(0)
        for low, length in runs:
            shifted, _ = theory.division(a, num(1 << low))
            _, kept = theory.division(shifted, num(1 << length))
            total = total + mul(num(1 << low), kept)
        return total
    zeros = max(_zeros(a), _zeros(b))
    if zeros:
        unit = num(1 << zeros)
        return mul(unit, _joint(theory, theory.division(a, unit)[0], theory.division(b, unit)[0]))
    return _joint(theory, a, b)


def _joint(theory: Theory, a: Term, b: Term) -> Term:
    name = "bitand"
    if name not in theory.functions:
        theory.declare(name, (INT, INT), INT)
        n, m, zero = var("n", INT), var("m", INT), num(0)
        both = theory.call(name, n, m)
        theory.axiom("bits_either_order", [n, m], eq(both, theory.call(name, m, n)), both)
        theory.axiom("bits_same", [n], eq(theory.call(name, n, n), n), theory.call(name, n, n))
        theory.axiom("bits_natural", [n, m], implies(zero <= n, and_((zero <= both, both <= n))), both)
        theory.axiom("bits_negative", [n, m], implies(and_((n < zero, m < zero)), and_((both <= n, both <= m))), both)
    return theory.call(name, a, b)


def power_of_two(theory: Theory, n: Term) -> Term:
    """`2**n` for a natural number."""
    exponent = value_of(n)
    if exponent is not None and 0 <= exponent <= 1024:
        return num(1 << exponent)
    name = "power_of_two"
    if name not in theory.functions:
        theory.declare(name, (INT,), INT)
        m = var("n", INT)
        power = theory.call(name, m)
        theory.axiom("power_zero", [], eq(theory.call(name, num(0)), num(1)))
        theory.axiom("power_positive", [m], implies(num(0) <= m, and_((m < power, num(1) <= power))), power)
    return theory.call(name, n)
