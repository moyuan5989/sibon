"""Axioms for sets. A set is its members: sets with the same members are equal, and nothing depends on their order.

`listed` puts the elements into a sequence, in an order about which nothing is known.
"""
from __future__ import annotations

from collections.abc import Sequence
from typing import TYPE_CHECKING

from sibon.tool.vc.terms import BOOL, INT, Term, and_, eq, implies, ite, not_, num, or_, quantify, var

if TYPE_CHECKING:
    from sibon.tool.vc.theory import Theory


def declare_set(theory: Theory, sort: str, element: str) -> None:
    listing = theory.sequence_of(element)
    signatures: dict[str, tuple[tuple[str, ...], str]] = {
        "void": ((), sort), "in": ((sort, element), BOOL), "add": ((sort, element), sort), "without": ((sort, element), sort),
        "union": ((sort, sort), sort), "both": ((sort, sort), sort), "minus": ((sort, sort), sort), "differ": ((sort, sort), sort),
        "subset": ((sort, sort), BOOL), "equal": ((sort, sort), BOOL), "card": ((sort,), INT), "of": ((listing,), sort),
        "listed": ((sort,), listing), "place": ((sort, element), INT),
    }
    for op, (args, result) in signatures.items():
        theory.declare(f"{op}.{sort}", args, result)

    s, t, x, y = var("s", sort), var("t", sort), var("x", element), var("y", element)
    q, r, i, j = var("q", listing), var("r", listing), var("i", INT), var("j", INT)
    zero, one = num(0), num(1)
    size, at, on = theory.length, theory.at, theory.on
    void = theory.call(f"void.{sort}")

    def has(a: Term, e: Term) -> Term:
        return on("in", a, e)

    def card(a: Term) -> Term:
        return on("card", a)

    def of(a: Term) -> Term:
        return theory.call(f"of.{sort}", a)

    def rule(label: str, bound: Sequence[Term], body: Term, *patterns: Term | tuple[Term, ...]) -> None:
        theory.axiom(f"{label}.{sort}", bound, body, *patterns)

    # Members.
    more, less = on("add", s, x), on("without", s, x)
    rule("in_void", [x], not_(has(void, x)), has(void, x))
    rule("in_added", [s, x], has(more, x), more)
    rule("in_add", [s, x, y], eq(has(more, y), or_((eq(x, y), has(s, y)))), has(more, y), (has(s, y), more))
    rule("in_without", [s, x, y], eq(has(less, y), and_((has(s, y), not_(eq(x, y))))), has(less, y), (has(s, y), less))
    union, both, minus, differ = (on(op, s, t) for op in ("union", "both", "minus", "differ"))
    for op, whole, holds in (("union", union, or_((has(s, x), has(t, x)))), ("both", both, and_((has(s, x), has(t, x)))),
                             ("minus", minus, and_((has(s, x), not_(has(t, x))))),
                             ("differ", differ, not_(eq(has(s, x), has(t, x))))):
        rule(f"in_{op}", [s, t, x], eq(has(whole, x), holds), has(whole, x), (has(s, x), whole), (has(t, x), whole))

    # What changes nothing.
    rule("add_again", [s, x], implies(has(s, x), eq(more, s)), more)
    rule("without_missing", [s, x], implies(not_(has(s, x)), eq(less, s)), less)
    rule("union_void", [s], and_((eq(on("union", s, void), s), eq(on("union", void, s), s))), on("union", s, void), on("union", void, s))
    grown = on("add", t, x)
    rule("union_add", [s, t, x], eq(on("union", s, grown), on("add", union, x)), on("union", s, grown))

    # Comparison.
    equal, subset = on("equal", s, t), on("subset", s, t)
    patterns = [(has(s, x),), (has(t, x),)]
    rule("equal", [s, t], eq(equal, quantify("forall", [x], eq(has(s, x), has(t, x)), patterns)), equal)
    rule("extensional", [s, t], eq(equal, eq(s, t)), equal)
    rule("subset", [s, t], eq(subset, quantify("forall", [x], implies(has(s, x), has(t, x)), patterns)), subset)
    rule("subset_card", [s, t], implies(subset, and_((card(s) <= card(t), implies(eq(card(s), card(t)), eq(s, t))))), subset)

    # The number of elements.
    rule("card_nonneg", [s], zero <= card(s), card(s))
    rule("card_void", [], eq(card(void), zero), card(void))
    rule("card_zero", [s], implies(eq(card(s), zero), eq(s, void)), card(s))
    rule("card_none", [s], or_((eq(card(s), zero), quantify("exists", [x], has(s, x), [(has(s, x),)]))), card(s))
    rule("card_some", [s, x], implies(has(s, x), one <= card(s)), (has(s, x), card(s)))
    rule("card_add", [s, x], eq(card(more), card(s) + ite(has(s, x), zero, one)), card(more))
    rule("card_without", [s, x], eq(card(less), card(s) - ite(has(s, x), one, zero)), card(less))
    rule("card_both", [s, t], and_((card(both) <= card(s), card(both) <= card(t))), card(both))
    rule("card_union", [s, t], eq(card(union), card(s) + card(t) - card(both)), card(union))
    rule("card_minus", [s, t], eq(card(minus), card(s) - card(both)), card(minus))
    rule("card_differ", [s, t], eq(card(differ), card(s) + card(t) - card(both) - card(both)), card(differ))

    # The set of the elements of a sequence.
    made, item = of(q), at(q, i)
    inside = and_((zero <= i, i < size(q)))
    rule("of_nil", [], eq(of(theory.nil(listing)), void), of(theory.nil(listing)))
    rule("of_append", [q, x], eq(of(theory.append(q, x)), on("add", made, x)), of(theory.append(q, x)))
    rule("of_concat", [q, r], eq(of(theory.concat(q, r)), on("union", made, of(r))), of(theory.concat(q, r)))
    rule("in_of", [q, x], eq(has(made, x), theory.contains(q, x)), has(made, x), (theory.contains(q, x), made))
    rule("of_at", [q, i], implies(inside, has(made, item)), (item, made))
    rule("card_of", [q], card(made) <= size(q), card(made))
    distinct, order = eq(card(made), size(q)), and_((zero <= i, i < j, j < size(q)))
    repeated = quantify("exists", [i, j], and_((order, eq(item, at(q, j)))), [(item, at(q, j))])
    rule("repeated", [q], or_((distinct, repeated)), card(made))
    rule("distinct", [q, i, j], implies(and_((distinct, order)), not_(eq(item, at(q, j)))), (card(made), item, at(q, j)))

    # The elements as a sequence.
    row, place = on("listed", s), on("place", s, x)
    there = at(row, i)
    rule("len_listed", [s], eq(size(row), card(s)), row)
    rule("listed_at", [s, i], implies(and_((zero <= i, i < size(row))), and_((has(s, there), eq(on("place", s, there), i)))), there)
    rule("place", [s, x], implies(has(s, x), and_((zero <= place, place < size(row), eq(at(row, place), x)))), place, (has(s, x), row))
    rule("in_listed", [s, x], eq(theory.contains(row, x), has(s, x)), theory.contains(row, x))
    rule("count_listed", [s, x], eq(on("count", row, x), ite(has(s, x), one, zero)), on("count", row, x))
    rule("of_listed", [s], eq(of(row), s), of(row))
    rule("distinct_listed", [s], theory.distinct(row), theory.distinct(row))

    if element == INT:
        def total(a: Term) -> Term:
            return on("sum", on("listed", a))

        rule("total_void", [], eq(total(void), zero), total(void))
        rule("total_add", [s, x], eq(total(more), total(s) + ite(has(s, x), zero, x)), total(more))
        rule("total_without", [s, x], eq(total(less), total(s) - ite(has(s, x), x, zero)), total(less))
