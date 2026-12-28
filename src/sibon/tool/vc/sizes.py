"""The size of a value: a natural number that is larger than the size of every part.

It is the sum of the sizes of the parts, and one more for each part. A number has none. So the size of a text or of a sequence
of numbers is its length. `weight` in `replay/values.py` computes the same number.
"""
from __future__ import annotations

from collections.abc import Sequence
from typing import TYPE_CHECKING

from sibon.tool.vc.terms import BOOL, INT, TRUE, Term, and_, app, eq, implies, num, var

if TYPE_CHECKING:
    from sibon.tool.vc.theory import Theory

ZERO = num(0)


def is_flat(theory: Theory, sort: str) -> bool:
    """Numbers, functions, values of an unknown type, and constructors without fields have the size 0."""
    if sort in theory.datatypes:
        return not any(c.fields for c in theory.datatypes[sort])
    return sort in (INT, BOOL) or sort in theory.arrows or sort in theory.abstract


def varies(theory: Theory, sort: str, outer: frozenset[str] = frozenset()) -> bool:
    """Whether the values of a sort have different sizes."""
    if sort in outer or sort in theory.elements or sort in theory.maps or sort in theory.sets:
        return True
    return any(varies(theory, s, outer | {sort}) for c in theory.datatypes.get(sort, ()) for _, s in c.fields)


def size(theory: Theory, term: Term) -> Term:
    sort = term.sort
    if is_flat(theory, sort):
        return ZERO
    if sort in theory.elements and is_flat(theory, theory.elements[sort]):
        return theory.length(term)
    name = f"size.{sort}"
    if name not in theory.functions:
        theory.declare(name, (sort,), INT)
        _define(theory, sort)
    return theory.on("size", term)


def _define(theory: Theory, sort: str) -> None:
    def of(term: Term) -> Term:
        return size(theory, term)

    def rule(label: str, bound: Sequence[Term], body: Term, *patterns: Term | tuple[Term, ...]) -> None:
        """A rule for proofs that mention the size of a value of this sort."""
        theory.axiom(f"size_{label}.{sort}", bound, body, *patterns, beside=[of(whole)])

    def total(parts: Sequence[Term]) -> Term:
        result = num(len(parts))
        for part in parts:
            result = result + of(part)
        return result

    whole = var("w", sort)
    rule("natural", [whole], ZERO <= of(whole), of(whole))
    if sort in theory.elements:
        x, i, n, t = var("x", theory.elements[sort]), var("i", INT), var("n", INT), var("t", sort)
        length, item = theory.length(whole), theory.at(whole, i)
        nil, longer, both = theory.nil(sort), theory.append(whole, x), theory.concat(whole, t)
        start, rest = theory.take(whole, n), theory.drop(whole, n)
        theory.axiom(f"size_nil.{sort}", [], eq(of(nil), ZERO), nil, beside=[of(nil)])
        rule("element", [whole, i], implies(and_((ZERO <= i, i < length)), of(item) < of(whole)), of(item))
        rule("contained", [whole, x], implies(theory.contains(whole, x), of(x) < of(whole)), (theory.contains(whole, x), of(x)))
        rule("append", [whole, x], eq(of(longer), of(whole) + of(x) + 1), of(longer))
        rule("concat", [whole, t], eq(of(both), of(whole) + of(t)), of(both))
        rule("take", [whole, n], implies(and_((ZERO <= n, n <= length)), of(start) + length <= of(whole) + n), of(start))
        rule("drop", [whole, n], implies(and_((ZERO <= n, n <= length)), of(rest) + n <= of(whole)), of(rest))
        last, first = theory.at(whole, n), theory.at(whole, ZERO)
        rule("last", [whole, n], implies(and_((ZERO <= n, eq(n + 1, length))), eq(of(whole), of(start) + of(last) + 1)), of(start))
        rule("first", [whole, n], implies(and_((eq(n, num(1)), n <= length)), eq(of(whole), of(rest) + of(first) + 1)), of(rest))
    elif sort in theory.maps:
        k = var("k", theory.maps[sort][0])
        value, keys, values = theory.on("get", whole, k), theory.on("keys", whole), theory.on("values", whole)
        if not is_flat(theory, value.sort):
            rule("value", [whole, k], implies(theory.on("has", whole, k), of(value) < of(whole)), of(value))
        rule("keys", [whole], of(keys) <= of(whole), (of(keys), of(whole)))
        rule("values", [whole], of(values) <= of(whole), (of(values), of(whole)))
    elif sort in theory.sets:
        x, listed = var("x", theory.sets[sort]), theory.on("listed", whole)
        rule("member", [whole, x], implies(theory.on("in", whole, x), of(x) < of(whole)), (theory.on("in", whole, x), of(x)))
        rule("listed", [whole], eq(of(listed), of(whole)), of(listed))
    else:
        cases = theory.datatypes[sort]
        for case in cases:
            fields = [var(f"f.{i}", s) for i, (_, s) in enumerate(case.fields)]
            made = app(case.name, fields, sort)
            parts = [app(selector, (whole,), s) for selector, s in case.fields]
            in_union = sort.startswith("Union<")
            rule(f"made {case.name}", fields, eq(of(made), of(fields[0]) if in_union else total(fields)), of(made))
            is_case = app(f"(_ is |{case.name}|)", (whole,), BOOL) if len(cases) > 1 else TRUE
            meaning = implies(is_case, eq(of(whole), of(parts[0]) if in_union else total(parts)))
            patterns = [of(p) if of(p).op.startswith("size.") else (of(p), of(whole)) for p in parts if not is_flat(theory, p.sort)]
            if patterns:
                rule(f"parts {case.name}", [whole], meaning, *patterns)
