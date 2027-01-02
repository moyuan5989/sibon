"""Axioms for dictionaries: distinct keys in the order of insertion, and a value for each.

`==` in Python ignores the order, but a program can observe it. So `same` is a relation of its own, from which
equality in the model does not follow.
"""
from __future__ import annotations

from collections.abc import Sequence
from typing import TYPE_CHECKING

from sibon.tool.vc.terms import BOOL, INT, Term, and_, eq, implies, ite, not_, num, or_, quantify, var

if TYPE_CHECKING:
    from sibon.tool.vc.theory import Theory


def declare_map(theory: Theory, sort: str, key: str, value: str) -> None:
    keys_sort, values_sort = theory.sequence_of(key), theory.sequence_of(value)
    signatures: dict[str, tuple[tuple[str, ...], str]] = {
        "empty": ((), sort), "has": ((sort, key), BOOL), "get": ((sort, key), value), "keys": ((sort,), keys_sort),
        "values": ((sort,), values_sort), "place": ((sort, key), INT), "set": ((sort, key, value), sort),
        "without": ((sort, key), sort), "merged": ((sort, sort), sort), "same": ((sort, sort), BOOL),
    }
    for op, (args, result) in signatures.items():
        theory.declare(f"{op}.{sort}", args, result)

    d, e, k, j = var("d", sort), var("e", sort), var("k", key), var("j", key)
    v, i = var("v", value), var("i", INT)
    zero, one = num(0), num(1)
    size, at = theory.length, theory.at
    empty = theory.call(f"empty.{sort}")

    def has(m: Term, x: Term) -> Term:
        return theory.on("has", m, x)

    def get(m: Term, x: Term) -> Term:
        return theory.on("get", m, x)

    def keys(m: Term) -> Term:
        return theory.on("keys", m)

    def values(m: Term) -> Term:
        return theory.on("values", m)

    def rule(label: str, bound: Sequence[Term], body: Term, *patterns: Term | tuple[Term, ...]) -> None:
        theory.axiom(f"{label}.{sort}", bound, body, *patterns)

    # The keys are distinct: `place` is the position of a key.
    rule("distinct_keys", [d], theory.distinct(keys(d)), theory.distinct(keys(d)))
    place = theory.on("place", d, k)
    inside = and_((zero <= i, i < size(keys(d))))
    listed = at(keys(d), i)
    rule("key_at", [d, i], implies(inside, and_((has(d, listed), eq(theory.on("place", d, listed), i)))), listed)
    # A quantifier over the keys is not a term that `(has(d, k), keys(d))` would find, so `has(d, k)` is enough.
    theory.axiom(f"place.{sort}", [d, k], implies(has(d, k), and_((zero <= place, place < size(keys(d)), eq(at(keys(d), place), k)))),
                 place, has(d, k), beside=[keys(d)])
    rule("in_keys", [d, k], eq(theory.contains(keys(d), k), has(d, k)), theory.contains(keys(d), k))
    rule("count_keys", [d, k], eq(theory.on("count", keys(d), k), ite(has(d, k), one, zero)), theory.on("count", keys(d), k))
    rule("no_keys", [d], implies(eq(size(keys(d)), zero), eq(d, empty)), keys(d))
    # What holds for every key holds for the first one, if the length says that there is one.
    first = has(d, at(keys(d), zero))
    theory.axiom(f"first_key.{sort}", [d], implies(zero < size(keys(d)), first), size(keys(d)), late=True)
    rule("len_values", [d], eq(size(values(d)), size(keys(d))), values(d))
    rule("value_at", [d, i], implies(inside, eq(at(values(d), i), get(d, listed))), at(values(d), i))
    rule("value_of", [d, k], implies(has(d, k), eq(at(values(d), place), get(d, k))), (get(d, k), values(d)))

    rule("has_empty", [k], not_(has(empty, k)), has(empty, k))
    rule("keys_empty", [], eq(keys(empty), theory.nil(keys_sort)), keys(empty))
    rule("values_empty", [], eq(values(empty), theory.nil(values_sort)), values(empty))

    new = theory.on("set", d, k, v)
    rule("set", [d, k, v], and_((has(new, k), eq(get(new, k), v))), new)
    rule("has_set", [d, k, v, j], eq(has(new, j), or_((eq(j, k), has(d, j)))), has(new, j), (has(d, j), new))
    rule("get_set", [d, k, v, j], implies(and_((has(d, j), not_(eq(j, k)))), eq(get(new, j), get(d, j))),
         get(new, j), (get(d, j), new))
    rule("set_again", [d, k, v], implies(and_((has(d, k), eq(get(d, k), v))), eq(new, d)), new)
    rule("keys_set", [d, k, v], and_((implies(has(d, k), eq(keys(new), keys(d))),
                                      implies(not_(has(d, k)), eq(keys(new), theory.append(keys(d), k))))), keys(new))
    rule("values_set", [d, k, v], and_((implies(has(d, k), eq(values(new), theory.update(values(d), place, v))),
                                        implies(not_(has(d, k)), eq(values(new), theory.append(values(d), v))))), values(new))

    less = theory.on("without", d, k)

    def removed(s: Term) -> Term:
        return theory.concat(theory.take(s, place), theory.drop(s, place + 1))

    rule("has_without", [d, k, j], eq(has(less, j), and_((has(d, j), not_(eq(j, k))))), has(less, j), (has(d, j), less))
    rule("get_without", [d, k, j], implies(and_((has(d, j), not_(eq(j, k)))), eq(get(less, j), get(d, j))),
         get(less, j), (get(d, j), less))
    rule("keys_without", [d, k], implies(has(d, k), eq(keys(less), removed(keys(d)))), keys(less))
    rule("values_without", [d, k], implies(has(d, k), eq(values(less), removed(values(d)))), values(less))
    rule("without_missing", [d, k], implies(not_(has(d, k)), eq(less, d)), less)

    both = theory.on("merged", d, e)
    rule("has_merged", [d, e, j], eq(has(both, j), or_((has(d, j), has(e, j)))), has(both, j))
    rule("get_merged", [d, e, j], implies(has(both, j), eq(get(both, j), ite(has(e, j), get(e, j), get(d, j)))), get(both, j))
    rule("merged_empty", [d], and_((eq(theory.on("merged", d, empty), d), eq(theory.on("merged", empty, d), d))),
         theory.on("merged", d, empty), theory.on("merged", empty, d))
    more = theory.on("set", e, k, v)
    rule("merged_set", [d, e, k, v], eq(theory.on("merged", d, more), theory.on("set", both, k, v)), theory.on("merged", d, more))
    rule("len_merged", [d, e], and_((size(keys(d)) <= size(keys(both)), size(keys(e)) <= size(keys(both)),
                                     size(keys(both)) <= size(keys(d)) + size(keys(e)))), keys(both))

    same = theory.on("same", d, e)
    agree = and_((eq(has(d, j), has(e, j)), implies(has(d, j), eq(get(d, j), get(e, j)))))
    rule("same", [d, e], eq(same, quantify("forall", [j], agree, [(has(d, j),), (has(e, j),), (get(d, j),), (get(e, j),)])), same)
    rule("len_same", [d, e], implies(same, eq(size(keys(d)), size(keys(e)))), same)
    rule("same_order", [d, e], implies(and_((same, eq(keys(d), keys(e)))), eq(d, e)), same)

    if value == INT:
        def total(m: Term) -> Term:
            return theory.on("sum", values(m))

        rule("sum_without", [d, k], implies(has(d, k), eq(total(less), total(d) - get(d, k))), total(less))
        rule("sum_same", [d, e], implies(same, eq(total(d), total(e))), same)
