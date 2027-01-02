"""Sorts, functions and axioms for the values of the subset.

A sequence is an uninterpreted sort with triggered axioms; text is a sequence of code points. Every function is
total. Outside the Python domain (an index out of range) the axioms say nothing about the result, so a proof
cannot depend on it. `tests/vc/test_theory.py` evaluates every axiom on Python values.
"""
from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence, Set
from dataclasses import dataclass
from functools import partial
from itertools import product

from sibon.tool.types.symbols import Module
from sibon.tool.types.ty import (
    Cap, Choice, DictOf, Exc, Fn, ListOf, MapView, Prim, Record, SeqView, SetOf, TupleFix, TupleOf, Ty, Union, Var, runtime_class, show,
)
from sibon.tool.vc.maps import declare_map
from sibon.tool.vc.sets import declare_set
from sibon.tool.vc.terms import (
    BOOL, INT, TRUE, Term, Unsupported, and_, app, compare, eq, implies, ite, mul, not_, num, or_, quantify, rewrite, substitute, unknowns, uses, value_of,
    var, variables,
)

TEXT = "Str"
NONE_SORT = "None"
CODE_POINTS = 0x110000
# `str(n)` fails from 10**4300 on. The solver only needs to know that the limit is large.
DIGITS = 4300
DIGIT_LIMIT = "digit.limit"
DIGIT_LIMIT_AT_LEAST = 10**100


@dataclass(frozen=True, slots=True)
class Constructor:
    name: str
    fields: tuple[tuple[str, str], ...]         # selector, sort


@dataclass(frozen=True, slots=True)
class Axiom:
    """`needs`: the axiom can matter only if a query contains all the symbols of one of these sets."""
    label: str
    formula: Term
    needs: tuple[frozenset[str], ...]
    unfolds: bool = False                       # the definition of a recursive function
    late: bool = False                          # costly, so only for a goal that has no proof without it
    extra: bool = False                         # left out in one more attempt if the solver runs out of resources
    pairs: bool = False                         # for every two elements of a list, so for a long proof it is most of the work


@dataclass(slots=True)
class About:
    """What queries need to know about a fact again and again. It holds as long as no function is declared."""
    fact: Term
    unfolded: Term | None = None
    hidden: tuple[Term, ...] | None = None


class _ByNeeds:
    """Axioms by the symbols that they need: the numbers of the axiom and of the set. `always`: the ones that need nothing."""

    def __init__(self, axioms: Sequence[Axiom]) -> None:
        self.axioms = axioms
        self.size = 0
        self.places: dict[str, list[tuple[int, int]]] = {}
        self.always: list[int] = []

    def grow(self) -> None:
        for i in range(self.size, len(self.axioms)):
            for j, needs in enumerate(self.axioms[i].needs):
                if not needs:
                    self.always.append(i)
                for name in needs:
                    self.places.setdefault(name, []).append((i, j))
        self.size = len(self.axioms)


UNFOLDINGS = 2                                  # of the definition of a recursive function, from each call in a goal

# What sequences, dictionaries and sets consist of. Other functions, such as `sorted` or those of a program, are derived.
_BASIC = frozenset({
    "nil", "len", "at", "append", "concat", "take", "drop", "update", "equal", "range",
    "empty", "has", "get", "keys", "values", "place", "set", "without", "merged", "same",
    "void", "in", "add", "union", "both", "minus", "differ", "subset", "card", "of", "listed",
})


def symbols_of(terms: Iterable[Term]) -> frozenset[str]:
    return frozenset(name for t in terms for name in uses(t).symbols)


class Theory:
    def __init__(self, module: Module) -> None:
        self.module = module
        self.functions: dict[str, tuple[tuple[str, ...], str]] = {}
        self.datatypes: dict[str, tuple[Constructor, ...]] = {}
        self.elements: dict[str, str] = {}                      # of each sequence sort
        self.maps: dict[str, tuple[str, str]] = {}              # the key and the value of each dictionary sort
        self.sets: dict[str, str] = {}                          # the element of each set sort
        self.commuting: dict[str, tuple[list[tuple[str, tuple[Term, ...]]], list[tuple[str, tuple[Term, ...]]]]] = {}       # see `commute`
        self.arrows: dict[str, tuple[tuple[str, ...], str]] = {}    # the arguments and the result of each function sort
        self.abstract: set[str] = set()                         # sorts about which nothing is known
        self.axioms: list[Axiom] = []
        self.texts: dict[str, Term] = {}
        self.own = _ByNeeds(self.axioms)
        self.others = _ByNeeds(())
        self.facts: dict[int, About] = {}
        self.declared_then = 0

    # --- declarations -----------------------------------------------------------------------------------

    def declare(self, name: str, args: Sequence[str], sort: str) -> None:
        self.functions[name] = (tuple(args), sort)

    def call(self, name: str, *args: Term) -> Term:
        return app(name, args, self.functions[name][1])

    def axiom(self, label: str, bound: Sequence[Term], body: Term, *patterns: Term | tuple[Term, ...], late: bool = False,
              pairs: bool = False, beside: Sequence[Term] = ()) -> None:
        """Without a pattern, the axiom is about constants and matters when all its symbols occur.

        `beside`: what has to occur somewhere in the proof in addition to a pattern.
        """
        triggers = [p if isinstance(p, tuple) else (p,) for p in patterns]
        needs = tuple(self.declared(symbols_of([*p, *beside])) for p in triggers) or (self.declared(symbols_of([body])),)
        self.axioms.append(Axiom(label, quantify("forall", bound, body, triggers), needs, late=late, pairs=pairs))

    def declared(self, names: Iterable[str]) -> frozenset[str]:
        return frozenset(n for n in names if n in self.functions)

    # --- sorts --------------------------------------------------------------------------------------------

    def sort(self, ty: Ty) -> str:
        match ty:
            case Prim("int"):
                return INT
            case Prim("bool"):
                return BOOL
            case Prim("str"):
                if TEXT not in self.elements:
                    self.sequence(TEXT, INT)
                return TEXT
            case Prim("None") | Cap():                          # nothing can be said about a capability
                self.datatypes.setdefault(NONE_SORT, (Constructor("none", ()),))
                return NONE_SORT
            case ListOf(elem) | TupleOf(elem) | SeqView(elem):
                return self.sequence_of(self.sort(elem))
            case DictOf(key, value) | MapView(key, value):
                return self.map_of(self.sort(key), self.sort(value))
            case SetOf(elem):
                return self.set_of(self.sort(elem))
            case Fn(params, result):
                return self.arrow([self.sort(p) for p in params], self.sort(result))
            case TupleFix(items):
                return self.product([self.sort(t) for t in items])
            case Record(name):
                info = self.module.records[name]
                return self.record(name, [(f.name, f.ty) for f in info.fields])
            case Choice(name, options):
                sort = f"class.{name}"
                self.datatypes[sort] = tuple(Constructor(f"{sort}.{option}", ()) for option in options)
                return sort
            case Var(owner, name):
                self.abstract.add(f"type.{owner}.{name}")
                return f"type.{owner}.{name}"
            case Exc(name):
                return self.record(name, [(f.name, f.ty) for f in self.module.exceptions[name].fields or ()])
            case Union(parts):
                cases = sorted((runtime_class(p), self.sort(p)) for p in parts)
                sort = f"Union<{','.join(f'{c}:{s}' for c, s in cases)}>"
                self.datatypes[sort] = tuple(Constructor(f"{sort}.{c}", ((f"{sort}.{c}.get", s),)) for c, s in cases)
                return sort
            case _:
                raise Unsupported(f"values of type `{show(ty)}`")

    def sequence_of(self, element: str) -> str:
        sort = f"Seq<{element}>"
        if sort not in self.elements:
            self.sequence(sort, element)
        return sort

    def map_of(self, key: str, value: str) -> str:
        sort = f"Map<{key},{value}>"
        if sort not in self.maps:
            self.maps[sort] = key, value
            declare_map(self, sort, key, value)
        return sort

    def set_of(self, element: str) -> str:
        sort = f"Set<{element}>"
        if sort not in self.sets:
            self.sets[sort] = element
            declare_set(self, sort, element)
        return sort

    def arrow(self, params: Sequence[str], result: str) -> str:
        sort = f"Fn<{','.join((*params, result))}>"
        if sort not in self.arrows:
            self.arrows[sort] = tuple(params), result
            self.declare(f"apply.{sort}", (sort, *params), result)
        return sort

    def product(self, items: Sequence[str]) -> str:
        sort = f"Tuple<{','.join(items)}>"
        self.datatypes[sort] = (Constructor(f"{sort}.new", tuple((f"{sort}.{i}", s) for i, s in enumerate(items))),)
        return sort

    def record(self, name: str, fields: Sequence[tuple[str, Ty]]) -> str:
        sort = f"class.{name}"
        if sort not in self.datatypes:
            self.datatypes[sort] = ()                                       # a field can refer to the record itself
            self.datatypes[sort] = (Constructor(f"{sort}.new", tuple((f"{sort}.{f}", self.sort(t)) for f, t in fields)),)
        return sort

    # --- datatypes ----------------------------------------------------------------------------------------

    def none(self) -> Term:
        return app("none", (), self.sort(Prim("None")))

    def new(self, sort: str, args: Sequence[Term]) -> Term:
        return app(self.datatypes[sort][0].name, args, sort)

    def part(self, value: Term, index: int) -> Term:
        """A component of a tuple or a record."""
        constructor = self.datatypes[value.sort][0]
        if value.kind == "app" and value.op == constructor.name:
            return value.args[index]
        selector, sort = constructor.fields[index]
        return app(selector, (value,), sort)

    def inject(self, sort: str, member: str, value: Term) -> Term:
        return app(f"{sort}.{member}", (value,), sort)

    def is_member(self, value: Term, member: str) -> Term:
        name = f"{value.sort}.{member}"
        if value.kind == "app" and any(value.op == c.name for c in self.datatypes[value.sort]):
            return TRUE if value.op == name else not_(TRUE)
        return app(f"(_ is |{name}|)", (value,), BOOL)

    def project(self, value: Term, member: str) -> Term:
        name = f"{value.sort}.{member}"
        if value.kind == "app" and value.op == name:
            return value.args[0]
        sort = next(c.fields[0][1] for c in self.datatypes[value.sort] if c.name == name)
        return app(f"{name}.get", (value,), sort)

    # --- integers -----------------------------------------------------------------------------------------

    def division(self, a: Term, b: Term) -> tuple[Term, Term]:
        """`a // b` and `a % b`. SMT-LIB's `div` agrees with Python for a positive divisor only."""
        x, y = value_of(a), value_of(b)
        if x is not None and y:
            return num(x // y), num(x % y)
        if y is not None and y > 0:
            return app("div", (a, b), INT), app("mod", (a, b), INT)
        if "floordiv" not in self.functions:
            self.declare("floordiv", (INT, INT), INT)
            self.declare("floormod", (INT, INT), INT)
            n, d, zero = var("n", INT), var("d", INT), num(0)
            quotient, remainder = self.call("floordiv", n, d), self.call("floormod", n, d)
            law = implies(not_(eq(d, zero)), and_((
                eq(n, mul(quotient, d) + remainder), implies(zero < d, and_((zero <= remainder, remainder < d))),
                implies(d < zero, and_((d < remainder, remainder <= zero))))))
            self.axiom("division", [n, d], law, quotient, remainder)
            # It follows, but only by reasoning about products of unknowns.
            near = and_(implies(and_((mul(num(q), d) <= n, n < mul(num(q + 1), d))), and_((eq(quotient, num(q)), eq(remainder, n - mul(num(q), d)))))
                        for q in (-1, 0, 1))
            self.axiom("division_near", [n, d], implies(zero < d, near), quotient, remainder, late=True)
            self.axiom("division_sign", [n, d], implies(zero < d, eq(zero <= n, zero <= mul(quotient, d))), quotient, late=True)
        return self.call("floordiv", a, b), self.call("floormod", a, b)

    # --- operations on sequences and dictionaries --------------------------------------------------------------------------

    def on(self, op: str, s: Term, *rest: Term) -> Term:
        return self.call(f"{op}.{s.sort}", s, *rest)

    def unset(self, sort: str) -> Term:
        """Some value, of which nothing is known."""
        if f"unset.{sort}" not in self.functions:
            self.declare(f"unset.{sort}", (), sort)
        return self.call(f"unset.{sort}")

    def nil(self, sort: str) -> Term:
        return self.call(f"nil.{sort}")

    def length(self, s: Term) -> Term:
        return num(0) if s.op == f"nil.{s.sort}" else self.on("len", s)

    def at(self, s: Term, i: Term) -> Term:
        return self.on("at", s, i)

    def append(self, s: Term, x: Term) -> Term:
        return self.on("append", s, x)

    def concat(self, s: Term, t: Term) -> Term:
        return self.on("concat", s, t)

    def take(self, s: Term, n: Term) -> Term:
        return self.on("take", s, n)

    def drop(self, s: Term, n: Term) -> Term:
        return self.on("drop", s, n)

    def update(self, s: Term, i: Term, x: Term) -> Term:
        return self.on("update", s, i, x)

    def equal(self, s: Term, t: Term) -> Term:
        return TRUE if s == t else self.on("equal", s, t)

    def only_element(self, s: Term) -> Term | None:
        """`x`, if `s` is written as a sequence of only `x`. In text, `x` must be sure to be a code point."""
        if s.op != f"append.{s.sort}" or s.args[0] != self.nil(s.sort):
            return None
        x = s.args[1]
        known = value_of(x)
        return x if s.sort != TEXT or x.op == f"at.{TEXT}" or known is not None and 0 <= known < CODE_POINTS else None

    def contains(self, s: Term, x: Term) -> Term:
        return self.on("contains", s, x)

    def step(self, s: Term, i: Term) -> Term:
        """What a loop learns when it consumes element `i`. As an axiom it would unfold without end."""
        return eq(self.take(s, i + 1), self.append(self.take(s, i), self.at(s, i)))

    def sequence(self, sort: str, element: str) -> None:
        """Declare a sequence sort. An axiom about `op` has a trigger that contains `op`."""
        self.elements[sort] = element
        signatures: dict[str, tuple[tuple[str, ...], str]] = {
            "nil": ((), sort), "len": ((sort,), INT), "at": ((sort, INT), element), "append": ((sort, element), sort),
            "concat": ((sort, sort), sort), "take": ((sort, INT), sort), "drop": ((sort, INT), sort),
            "equal": ((sort, sort), BOOL), "reversed": ((sort,), sort),
        }
        if sort == TEXT:
            signatures |= {"within": ((sort, sort), BOOL), "lt": ((sort, sort), BOOL)}
        else:
            signatures |= {"update": ((sort, INT, element), sort), "contains": ((sort, element), BOOL),
                           "count": ((sort, element), INT)}
        if element == INT and sort != TEXT:
            signatures["sum"] = ((sort,), INT)
        for op, (args, result) in signatures.items():
            self.declare(f"{op}.{sort}", args, result)
        self.sequence_axioms(sort, element)
        if "sum" in signatures:
            self.sum_axioms(sort)
        if sort == TEXT:
            self.text_axioms()

    def sequence_axioms(self, sort: str, element: str) -> None:
        """`append` on text takes any integer. For one that is not a code point, only the length of the result is known."""
        s, t = var("s", sort), var("t", sort)
        x, y = var("x", element), var("y", element)
        i, n = var("i", INT), var("n", INT)
        size, at, append, concat = self.length, self.at, self.append, self.concat
        take, drop, update, contains = self.take, self.drop, self.update, self.contains
        nil = self.nil(sort)
        zero = num(0)
        inside = and_((zero <= i, i < size(s)))
        within = and_((zero <= n, n <= size(s)))

        def rule(label: str, bound: Sequence[Term], body: Term, *patterns: Term | tuple[Term, ...]) -> None:
            self.axiom(f"{label}.{sort}", bound, body, *patterns)

        rule("len_nonneg", [s], zero <= size(s), size(s))
        rule("len_nil", [], eq(self.on("len", nil), zero))
        rule("nil_unique", [s], implies(eq(size(s), zero), eq(s, nil)), size(s))
        rule("len_append", [s, x], eq(size(append(s, x)), size(s) + 1), append(s, x))
        rule("at_append_last", [s, x], implies(fits(sort, x), eq(at(append(s, x), size(s)), x)), append(s, x))
        rule("at_append", [s, x, i], implies(inside, eq(at(append(s, x), i), at(s, i))), at(append(s, x), i), (at(s, i), append(s, x)))
        rule("len_concat", [s, t], eq(size(concat(s, t)), size(s) + size(t)), concat(s, t))
        rule("at_concat", [s, t, i],
             and_((implies(inside, eq(at(concat(s, t), i), at(s, i))),
                   implies(and_((size(s) <= i, i < size(s) + size(t))), eq(at(concat(s, t), i), at(t, i - size(s)))))),
             at(concat(s, t), i))
        rule("at_concat_left", [s, t, i], implies(inside, eq(at(concat(s, t), i), at(s, i))), (at(s, i), concat(s, t)))
        rule("at_concat_right", [s, t, i], implies(and_((zero <= i, i < size(t))), eq(at(concat(s, t), size(s) + i), at(t, i))),
             (at(t, i), concat(s, t)))
        rule("concat_nil", [s], and_((eq(concat(s, nil), s), eq(concat(nil, s), s))), concat(s, nil), concat(nil, s))
        rule("concat_append", [s, t, x], eq(concat(s, append(t, x)), append(concat(s, t), x)), concat(s, append(t, x)))
        rule("len_take", [s, n], implies(within, eq(size(take(s, n)), n)), take(s, n))
        rule("at_take", [s, n, i], implies(and_((within, zero <= i, i < n)), eq(at(take(s, n), i), at(s, i))),
             at(take(s, n), i), (at(s, i), take(s, n)))
        rule("take_ends", [s, n], and_((implies(eq(n, size(s)), eq(take(s, n), s)), implies(eq(n, zero), eq(take(s, n), nil)))),
             take(s, n))
        rule("len_drop", [s, n], implies(within, eq(size(drop(s, n)), size(s) - n)), drop(s, n))
        rule("at_drop", [s, n, i], implies(and_((within, zero <= i, i < size(s) - n)), eq(at(drop(s, n), i), at(s, i + n))),
             at(drop(s, n), i))
        rule("at_drop_back", [s, n, i], implies(and_((within, n <= i, i < size(s))), eq(at(drop(s, n), i - n), at(s, i))),
             (at(s, i), drop(s, n)))
        rule("drop_ends", [s, n], and_((implies(eq(n, size(s)), eq(drop(s, n), nil)), implies(eq(n, zero), eq(drop(s, n), s)))),
             drop(s, n))
        # Slices of slices, and slices of what was put together. Each rule moves a slice inwards, so none can go on forever.
        m, inside_n = var("m", INT), and_((zero <= n, n < size(s)))
        rule("take_take", [s, n, m], implies(and_((within, zero <= m, m <= n)), eq(take(take(s, n), m), take(s, m))), take(take(s, n), m))
        rest = and_((within, zero <= m, m <= size(s) - n))
        rule("drop_drop", [s, n, m], implies(rest, eq(drop(drop(s, n), m), drop(s, n + m))), drop(drop(s, n), m))
        rule("take_drop", [s, n, m], implies(rest, eq(take(drop(s, n), m), drop(take(s, n + m), n))), take(drop(s, n), m))
        rule("take_step", [s, n, m], implies(and_((inside_n, eq(m, n + 1))), eq(take(s, m), append(take(s, n), at(s, n)))),
             (take(s, n), take(s, m)))
        rule("take_append", [s, x, n], implies(within, eq(take(append(s, x), n), take(s, n))), take(append(s, x), n))
        rule("drop_append", [s, x, n], implies(within, eq(drop(append(s, x), n), append(drop(s, n), x))), drop(append(s, x), n))
        rule("take_concat", [s, t, n], implies(within, eq(take(concat(s, t), n), take(s, n))), take(concat(s, t), n))
        rule("drop_concat", [s, t, n], implies(within, eq(drop(concat(s, t), n), concat(drop(s, n), t))), drop(concat(s, t), n))

        equal = self.on("equal", s, t)
        same = quantify("forall", [i], implies(inside, eq(at(s, i), at(t, i))), [(at(s, i),), (at(t, i),)])
        rule("equal", [s, t], eq(equal, and_((eq(size(s), size(t)), same))), equal)
        rule("extensional", [s, t], implies(equal, eq(s, t)), equal)

        back = self.on("reversed", s)
        rule("split", [s, n], implies(within, eq(concat(take(s, n), drop(s, n)), s)), (take(s, n), drop(s, n)))
        rule("len_reversed", [s], eq(size(back), size(s)), back)
        rule("at_reversed", [s, i], implies(inside, eq(at(back, i), at(s, size(s) - 1 - i))), at(back, i))
        if sort == TEXT:
            return

        rule("len_update", [s, i, x], eq(size(update(s, i, x)), size(s)), update(s, i, x))
        rule("at_update", [s, i, x, n],
             implies(and_((inside, zero <= n, n < size(s))), eq(at(update(s, i, x), n), ite(eq(n, i), x, at(s, n)))),
             at(update(s, i, x), n), (at(s, n), update(s, i, x)))
        rule("at_updated", [s, i, x], implies(inside, eq(at(update(s, i, x), i), x)), update(s, i, x))
        twice = update(update(s, i, x), i, y)
        rule("update_twice", [s, i, x, y], implies(inside, eq(twice, update(s, i, y))), twice)

        some = quantify("exists", [i], and_((inside, eq(at(s, i), x))), [(at(s, i),)])
        rule("contains", [s, x], eq(contains(s, x), some), contains(s, x))
        rule("contains_at", [s, x, i], implies(and_((inside, eq(at(s, i), x))), contains(s, x)), (contains(s, x), at(s, i)))
        rule("contains_append", [s, x, y], eq(contains(append(s, x), y), or_((contains(s, y), eq(x, y)))),
             contains(append(s, x), y))
        rule("contains_concat", [s, t, x], eq(contains(concat(s, t), x), or_((contains(s, x), contains(t, x)))),
             contains(concat(s, t), x))

        def count(u: Term, z: Term) -> Term:
            return self.on("count", u, z)

        def one(a: Term, b: Term) -> Term:
            return ite(eq(a, b), num(1), zero)

        rule("count_bounds", [s, x], and_((zero <= count(s, x), count(s, x) <= size(s))), count(s, x))
        rule("count_contains", [s, x], eq(contains(s, x), num(1) <= count(s, x)), count(s, x))
        rule("count_nil", [x], eq(count(nil, x), zero), count(nil, x))
        rule("count_append", [s, x, y], eq(count(append(s, x), y), count(s, y) + one(x, y)), count(append(s, x), y))
        rule("count_concat", [s, t, x], eq(count(concat(s, t), x), count(s, x) + count(t, x)), count(concat(s, t), x))
        rule("count_update", [s, i, x, y],
             implies(inside, eq(count(update(s, i, x), y), count(s, y) - one(at(s, i), y) + one(x, y))),
             count(update(s, i, x), y))
        for label, part in ("take", take), ("drop", drop):
            # Loops that take elements from the front of a rest `s[n:]` compare it with `s[n + 1:]`.
            short, long = (part(s, n), part(s, n + 1)) if part is take else (part(s, n + 1), part(s, n))
            step = eq(count(long, x), count(short, x) + one(at(s, n), x))
            rule(f"count_{label}_step", [s, n, m, x], implies(and_((zero <= n, n < size(s), eq(m, n + 1))), step),
                 (count(part(s, n), x), count(part(s, m), x)))

    def sum_axioms(self, sort: str) -> None:
        s, t, x, i = var("s", sort), var("t", sort), var("x", INT), var("i", INT)

        def total(u: Term) -> Term:
            return self.on("sum", u)

        self.axiom(f"sum_nil.{sort}", [], eq(total(self.nil(sort)), num(0)))
        self.axiom(f"sum_append.{sort}", [s, x], eq(total(self.append(s, x)), total(s) + x), total(self.append(s, x)))
        self.axiom(f"sum_concat.{sort}", [s, t], eq(total(self.concat(s, t)), total(s) + total(t)), total(self.concat(s, t)))
        rest = self.drop(s, i)
        self.axiom(f"sum_first.{sort}", [s, i], implies(and_((eq(i, num(1)), i <= self.length(s))),
                                                        eq(total(s), self.at(s, num(0)) + total(rest))), total(rest))
        negative = quantify("exists", [i], and_((num(0) <= i, i < self.length(s), self.at(s, i) < 0)), [(self.at(s, i),)])
        self.axiom(f"sum_nonneg.{sort}", [s], or_((num(0) <= total(s), negative)), total(s))
        j, front, back = var("j", INT), total(self.take(s, i)), total(self.drop(s, var("j", INT)))
        self.axiom(f"sum_cut.{sort}", [s, i, j], implies(and_((num(0) <= i, i < self.length(s), eq(j, i + 1))),
                                                         eq(front + self.at(s, i) + back, total(s))), (front, back))
        self.axiom(f"sum_update.{sort}", [s, i, x],
                   implies(and_((num(0) <= i, i < self.length(s))),
                           eq(total(self.update(s, i, x)), total(s) - self.at(s, i) + x)), total(self.update(s, i, x)))

    def text_axioms(self) -> None:
        s, t, u, i = var("s", TEXT), var("t", TEXT), var("u", TEXT), var("i", INT)

        def less(a: Term, b: Term) -> Term:
            return self.on("lt", a, b)

        def within(a: Term, b: Term) -> Term:
            return self.on("within", a, b)

        point = self.at(s, i)
        self.axiom("code_point", [s, i], implies(and_((num(0) <= i, i < self.length(s))),
                                                 and_((num(0) <= point, point < num(CODE_POINTS)))), point)
        self.axiom("lt_total", [s, t], and_((or_((less(s, t), eq(s, t), less(t, s))),
                                             not_(and_((less(s, t), less(t, s)))))), less(s, t))
        self.axiom("lt_irreflexive", [s], not_(less(s, s)), less(s, s))
        first, second, characters = self.at(s, num(0)), self.at(t, num(0)), and_((eq(self.length(s), num(1)), eq(self.length(t), num(1))))
        self.axiom("lt_first", [s, t], implies(and_((num(0) < self.length(s), num(0) < self.length(t))),
                                               and_((implies(first < second, less(s, t)), implies(less(s, t), first <= second),
                                                     implies(and_((characters, eq(first, second))), eq(s, t))))), less(s, t))
        self.axiom("lt_transitive", [s, t, u], implies(and_((less(s, t), less(t, u))), less(s, u)), (less(s, t), less(t, u)))
        self.axiom("within_reflexive", [s], within(s, s), within(s, s))
        self.axiom("within_concat", [s, t, u], implies(or_((within(u, s), within(u, t))), within(u, self.concat(s, t))),
                   within(u, self.concat(s, t)))
        self.axiom("within_len", [s, t], implies(within(s, t), self.length(s) <= self.length(t)), within(s, t))
        self.axiom("within_empty", [s, t], implies(eq(self.length(s), num(0)), within(s, t)), within(s, t))

        # A single character `u` is in a text if it is at one of its positions.
        single, character, x = eq(self.length(u), num(1)), self.at(u, num(0)), var("x", INT)
        here = and_((num(0) <= i, i < self.length(s), eq(point, character)))
        self.axiom("character", [s, u], implies(single, eq(within(u, s), quantify("exists", [i], here, [(point,)]))), within(u, s))
        self.axiom("character_at", [s, u, i], implies(and_((single, here)), within(u, s)), (within(u, s), point))
        self.axiom("character_append", [s, u, x], implies(and_((single, fits(TEXT, x))),
                                                          eq(within(u, self.append(s, x)), or_((within(u, s), eq(x, character))))),
                   within(u, self.append(s, x)))
        self.axiom("character_concat", [s, t, u], implies(single, eq(within(u, self.concat(s, t)), or_((within(u, s), within(u, t))))),
                   within(u, self.concat(s, t)))

    # --- text ----------------------------------------------------------------------------------------------

    def text(self, value: str) -> Term:
        """A literal is a constant with known length, content and order among the literals."""
        sort = self.sort(Prim("str"))
        if not value:
            return self.nil(sort)
        if value not in self.texts:
            name = f"text.{len(self.texts)}"
            self.declare(name, (), sort)
            new = self.call(name)
            needs = (frozenset({name}),)
            content = [eq(self.length(new), num(len(value))), *(eq(self.at(new, num(i)), num(ord(c))) for i, c in enumerate(value))]
            self.axioms.append(Axiom(f"literal {value!r}", and_(content), needs))
            for other, term in self.texts.items():
                low, high = (term, new) if other < value else (new, term)
                order = and_((not_(eq(low, high)), self.on("lt", low, high)))
                self.axioms.append(Axiom("literal order", order, (frozenset({name, term.op}),)))
            self.texts[value] = new
        return self.texts[value]

    def digits(self, n: Term) -> Term:
        """`str(n)`"""
        sort = self.sort(Prim("str"))
        if "digits" not in self.functions:
            self.declare("digits", (INT,), sort)
            m, k = var("n", INT), var("m", INT)
            text = self.call("digits", m)
            self.axiom("digits_len", [m], num(1) <= self.length(text), text)
            self.axiom("digits_injective", [m, k], implies(eq(text, self.call("digits", k)), eq(m, k)), (text, self.call("digits", k)))
        return self.call("digits", n)

    def digit_limit(self) -> Term:
        if DIGIT_LIMIT not in self.functions:
            self.declare(DIGIT_LIMIT, (), INT)
            self.axiom("digit_limit", [], num(DIGIT_LIMIT_AT_LEAST) <= self.call(DIGIT_LIMIT))
        return self.call(DIGIT_LIMIT)

    # --- iterators as sequences ----------------------------------------------------------------------------

    def range(self, low: Term, high: Term) -> Term:
        """`range(low, high)`"""
        sort = self.sequence_of(INT)
        if "range" not in self.functions:
            self.declare("range", (INT, INT), sort)
            a, b, i, n = var("a", INT), var("b", INT), var("i", INT), var("n", INT)
            whole = self.call("range", a, b)
            size = self.length(whole)
            self.axiom("len_range", [a, b], eq(size, ite(a <= b, b - a, num(0))), whole)
            self.axiom("at_range", [a, b, i], implies(and_((num(0) <= i, i < b - a)), eq(self.at(whole, i), a + i)), self.at(whole, i))
            self.axiom("take_range", [a, b, n], implies(and_((num(0) <= n, n <= b - a)),
                                                        eq(self.take(whole, n), self.call("range", a, a + n))), self.take(whole, n))
        return self.call("range", low, high)

    def columns_of(self, s: Term) -> tuple[Term, Term, Term] | None:
        """A dictionary with its keys and values, if a sequence is written as its keys, its values or its items."""
        first = s.args[0] if s.op.startswith("zip<") else s
        if first.op.partition(".")[0] not in ("keys", "values") or not first.args:
            return None
        table = first.args[0]
        keys, values = self.on("keys", table), self.on("values", table)
        return (table, keys, values) if s in (keys, values) or s.op.startswith("zip<") and s.args == (keys, values) else None

    def columns_at(self, columns: tuple[Term, Term, Term], raw: Term, x: Term) -> tuple[Term, Term]:
        """The key and the value that belong to an element of the keys or of the items of a dictionary."""
        return (x, self.on("get", columns[0], x)) if raw == columns[1] else (self.part(x, 0), self.part(x, 1))

    def by_columns(self, raw: Term, x: Term, terms: Sequence[Term]) -> tuple[Term, Term, Sequence[Term]]:
        """The same comprehension over the columns of a dictionary that it uses: the keys, the values, or both.

        `[v for k, v in d.items() if k]` and `[d[k] for k in d if k]` become one term, and `sum(d[k] for k in d)` is `sum(d.values())`.
        """
        whole, *length = raw.args if raw.op.startswith("take.") else (raw,)
        columns = self.columns_of(whole)
        if columns is None or whole == columns[2]:
            return raw, x, terms
        _, keys, values = columns
        paired = self.paired(keys, values)
        key, value = self.columns_at(columns, whole, x)
        one, other = var(f"{x.op}.key", key.sort), var(f"{x.op}.value", value.sort)
        found = [substitute(t, {value: other, key: one}) for t in terms]
        used = {v for t in found for v in variables(t)}
        if x in used:                                           # the pair as a whole
            return raw, x, terms
        if one not in used or other not in used:
            source, element_ = (keys, one) if other not in used else (values, other)
        else:
            source, element_ = paired, var(x.op, self.elements[paired.sort])
            parts = {one: self.part(element_, 0), other: self.part(element_, 1)}
            found = [substitute(t, parts) for t in found]
        return self.take(source, *length) if length else source, element_, found

    def paired(self, first: Term, second: Term) -> Term:
        """`zip(first, second)` for sequences of equal length."""
        left, right = self.elements[first.sort], self.elements[second.sort]
        pair = self.product((left, right))
        sort = self.sequence_of(pair)
        name = f"zip<{first.sort},{second.sort}>"
        if name not in self.functions:
            self.declare(name, (first.sort, second.sort), sort)
            s, t, i, n = var("s", first.sort), var("t", second.sort), var("i", INT), var("n", INT)
            x, y = var("x", left), var("y", right)
            whole = self.call(name, s, t)
            level = eq(self.length(s), self.length(t))
            self.axiom(f"len_{name}", [s, t], implies(level, eq(self.length(whole), self.length(s))), whole)
            self.axiom(f"at_{name}", [s, t, i], implies(and_((level, num(0) <= i, i < self.length(s))),
                                                        eq(self.at(whole, i), self.new(pair, (self.at(s, i), self.at(t, i))))),
                       self.at(whole, i), (self.at(s, i), whole), (self.at(t, i), whole))
            self.axiom(f"take_{name}", [s, t, n],
                       implies(and_((level, num(0) <= n, n <= self.length(s))),
                               eq(self.take(whole, n), self.call(name, self.take(s, n), self.take(t, n)))), self.take(whole, n))
            longer = self.call(name, self.append(s, x), self.append(t, y))
            self.axiom(f"append_{name}", [s, t, x, y], implies(and_((level, fits(first.sort, x), fits(second.sort, y))),
                                                               eq(longer, self.append(whole, self.new(pair, (x, y))))), longer)
        return self.call(name, first, second)

    def flat(self, s: Term) -> Term:
        """The elements of the elements of a sequence, in order."""
        outer, inner = s.sort, self.elements[s.sort]
        name = f"flat.{outer}"
        if name not in self.functions:
            self.declare(name, (outer,), inner)
            t, u, part = var("s", outer), var("t", outer), var("p", inner)
            x, i, j = var("x", self.elements[inner]), var("i", INT), var("j", INT)
            whole = self.call(name, t)
            nil, longer, both = self.nil(outer), self.append(t, part), self.concat(t, u)
            row = self.at(t, j)
            inside = and_((num(0) <= j, j < self.length(t)))
            self.axiom(f"nil_{name}", [], eq(self.call(name, nil), self.nil(inner)), self.call(name, nil))
            self.axiom(f"append_{name}", [t, part], eq(self.call(name, longer), self.concat(whole, part)), self.call(name, longer))
            self.axiom(f"concat_{name}", [t, u], eq(self.call(name, both), self.concat(whole, self.call(name, u))), self.call(name, both))
            self.axiom(f"kept_{name}", [t, j, x], implies(and_((inside, self.contains(row, x))), self.contains(whole, x)),
                       (self.contains(row, x), whole))
            item = self.at(row, i)
            self.axiom(f"item_{name}", [t, j, i], implies(and_((inside, num(0) <= i, i < self.length(row))), self.contains(whole, item)),
                       (item, whole))
            origin = quantify("exists", [j], and_((inside, self.contains(row, self.at(whole, i)))), [(row,)])
            self.axiom(f"origin_{name}", [t, i], implies(and_((num(0) <= i, i < self.length(whole))), origin), self.at(whole, i))
        return self.call(name, s)

    # --- further functions, declared when first used -----------------------------------------------------------

    def filled(self, sort: str, x: Term, n: Term) -> Term:
        """`[x] * n`"""
        name = f"filled.{sort}"
        if name not in self.functions:
            self.declare(name, (x.sort, INT), sort)
            y, m, i = var("x", x.sort), var("n", INT), var("i", INT)
            whole = self.call(name, y, m)
            self.axiom(f"len_{name}", [y, m], eq(self.length(whole), ite(num(0) <= m, m, num(0))), whole)
            self.axiom(f"at_{name}", [y, m, i], implies(and_((num(0) <= i, i < m)), eq(self.at(whole, i), y)), self.at(whole, i))
            if sort != TEXT:
                times, z = ite(num(0) <= m, m, num(0)), var("y", x.sort)
                self.axiom(f"count_{name}", [y, m, z], eq(self.on("count", whole, z), ite(eq(y, z), times, num(0))), self.on("count", whole, z))
                if x.sort == INT:
                    self.axiom(f"sum_{name}", [y, m], eq(self.on("sum", whole), mul(y, times)), self.on("sum", whole))
        return self.call(name, x, n)

    def first(self, s: Term, x: Term) -> Term:
        """`s.index(x)`, if `s` contains `x`."""
        name = f"first.{s.sort}"
        if name not in self.functions:
            self.declare(name, (s.sort, x.sort), INT)
            t, y, z, i = var("s", s.sort), var("x", x.sort), var("y", x.sort), var("i", INT)
            where, item = self.call(name, t, y), self.at(t, i)
            there = and_((num(0) <= where, where < self.length(t), eq(self.at(t, where), y)))
            self.axiom(f"there_{name}", [t, y], implies(self.contains(t, y), there), where)
            self.axiom(f"before_{name}", [t, y, i], implies(and_((num(0) <= i, i < self.length(t), eq(item, y))), where <= i), (where, item))
            longer = self.append(t, z)
            last = implies(eq(z, y), eq(self.call(name, longer, y), ite(self.contains(t, y), where, self.length(t))))
            self.axiom(f"append_{name}", [t, z, y], and_((last, implies(self.contains(t, y), eq(self.call(name, longer, y), where)))),
                       self.call(name, longer, y))
        return self.call(name, s, x)

    def without(self, s: Term, i: Term) -> Term:
        """`s` after `del s[i]`, for a position `i` in `s`."""
        name = f"cut.{s.sort}"
        if name not in self.functions:
            element = self.elements[s.sort]
            self.declare(name, (s.sort, INT), s.sort)
            t, n, y = var("s", s.sort), var("n", INT), var("y", element)
            whole, gone = self.call(name, t, n), self.at(t, n)

            def rule(label: str, bound: Sequence[Term], body: Term, pattern: Term) -> None:
                self.axiom(f"{label}_{name}", bound, implies(and_((num(0) <= n, n < self.length(t))), body), pattern)

            rule("parts", [t, n], eq(whole, self.concat(self.take(t, n), self.drop(t, n + 1))), whole)
            other = self.call(name, self.update(t, n, y), n)
            rule("same", [t, n, y], eq(other, whole), other)
            count = self.on("count", whole, y)
            rule("count", [t, n, y], eq(count, self.on("count", t, y) - ite(eq(gone, y), num(1), num(0))), count)
            some = self.contains(whole, y)
            rule("contains", [t, n, y], implies(not_(eq(gone, y)), eq(some, self.contains(t, y))), some)
            if element == INT:
                rule("sum", [t, n], eq(self.on("sum", whole), self.on("sum", t) - gone), self.on("sum", whole))
        return self.call(name, s, i)

    def repeated(self, s: Term, n: Term) -> Term:
        """`s * n`"""
        literal = next((v for v, term in self.texts.items() if term == s), "")
        x = num(ord(literal)) if len(literal) == 1 else self.only_element(s)
        if x is not None:
            return self.filled(s.sort, x, n)
        name = f"repeated.{s.sort}"
        if name not in self.functions:
            self.declare(name, (s.sort, INT), s.sort)
            t, m, i = var("s", s.sort), var("n", INT), var("i", INT)
            whole, size = self.call(name, t, m), self.length(t)
            self.axiom(f"len_{name}", [t, m], eq(self.length(whole), ite(num(0) <= m, mul(size, m), num(0))), whole)
            inside = and_((num(0) <= i, i < self.length(whole)))
            self.axiom(f"at_{name}", [t, m, i], implies(inside, eq(self.at(whole, i), self.at(t, self.division(i, size)[1]))),
                       self.at(whole, i))
            self.axiom(f"once_{name}", [t, m], implies(eq(m, num(1)), eq(whole, t)), whole)
            if s.sort != TEXT and self.elements[s.sort] == INT:
                total = mul(self.on("sum", t), ite(num(0) <= m, m, num(0)))
                self.axiom(f"sum_{name}", [t, m], eq(self.on("sum", whole), total), self.on("sum", whole))
        return self.call(name, s, n)

    def sorted(self, s: Term) -> Term:
        """`sorted(s)` for integers and text."""
        name = f"sorted.{s.sort}"
        element = self.elements[s.sort]
        if element not in (INT, TEXT):
            raise Unsupported("sorting anything but integers and text")
        if name not in self.functions:
            self.declare(name, (s.sort,), s.sort)
            t, x, i, j = var("s", s.sort), var("x", element), var("i", INT), var("j", INT)
            whole = self.call(name, t)
            low, high = self.at(whole, i), self.at(whole, j)
            ordered = low <= high if element == INT else not_(self.on("lt", high, low))
            self.permuted(name, [], t, whole, x)
            if element == INT:
                self.axiom(f"sum_{name}", [t], eq(self.on("sum", whole), self.on("sum", t)), self.on("sum", whole))
            self.axiom(f"order_{name}", [t, i, j], implies(and_((num(0) <= i, i <= j, j < self.length(t))), ordered), (low, high), pairs=True)
            first, second = self.at(t, i), self.at(t, j)
            self.unchanged(name, [t], i, j, first <= second if element == INT else not_(self.on("lt", second, first)))
            self.same_elements(name, [], s.sort, partial(compare, "<") if element == INT else partial(self.on, "lt"))
            self.commute(name, (), s.sort, sorts=True)
            here, following = self.at(t, i), self.at(t, i + 1)
            falls = not_(here <= following) if element == INT else self.on("lt", following, here)
            self.axiom(f"in_order_{name}", [t], or_((eq(whole, t), quantify("exists", [i], and_((num(0) <= i, i + 1 < self.length(t), falls)),
                                                                          [(here, following)]))), whole)
        return self.call(name, s)

    def distinct(self, s: Term) -> Term:
        """That no element occurs twice, as is known of the keys of a dictionary, the elements of a set, and what is chosen from them."""
        name = f"distinct.{s.sort}"
        if name not in self.functions:
            self.declare(name, (s.sort,), BOOL)
        return self.call(name, s)

    def same_elements(self, name: str, others: Sequence[Term], sort: str, less: Callable[[Term, Term], Term]) -> None:
        """Lists with the same elements are sorted to the same list. `others`: a key that tells all elements apart, if there is one."""
        t, u, i = var("s", sort), var("u", sort), var("i", INT)
        item = self.at(t, i)
        one, other = (self.call(name, *others, z) for z in (t, u))
        # The same length, and every element of `t` as often in `u`, so there is no room in `u` for anything else.
        differs = quantify("exists", [i], and_((num(0) <= i, i < self.length(t), not_(eq(self.on("count", t, item), self.on("count", u, item))))),
                           [(item,)])
        self.axiom(f"permutation_{name}", [t, u], or_((eq(one, other), not_(eq(self.length(t), self.length(u))), differs)), (one, other))
        # Without repeated elements nothing has to be counted.
        absent = [quantify("exists", [i], and_((num(0) <= i, i < self.length(a), not_(self.contains(b, self.at(a, i))))), [(self.at(a, i),)])
                  for a, b in ((t, u), (u, t))]
        self.axiom(f"distinct_{name}", [t, u], or_((eq(one, other), not_(self.distinct(t)), not_(self.distinct(u)), *absent)), (one, other), late=True)
        # The sorted list when an element goes, comes in between, or changes: `bisect` finds the same places in it.
        j, x, size = var("j", INT), var("x", self.elements[sort]), self.length(t)
        within = and_((num(0) <= i, i < size))
        fewer, more = (self.call(name, *others, z) for z in (self.without(t, i), self.append(t, x)))
        there = and_((within, num(0) <= j, j < size, eq(self.at(one, j), item)))
        self.axiom(f"without_{name}", [t, i, j], implies(there, eq(fewer, self.without(one, j))), (fewer, self.without(one, j)))
        for label, row in ("slot", one), ("own_slot", t):
            longer = self.concat(self.append(self.take(row, i), x), self.drop(row, i))
            fits = and_((eq(one, row), num(0) <= i, i <= size, implies(num(0) < i, not_(less(x, self.at(row, i - 1)))),
                         implies(i < size, not_(less(self.at(row, i), x)))))
            self.axiom(f"{label}_{name}", [t, i, x], implies(fits, eq(more, longer)), (more, longer))
        put = self.call(name, *others, self.concat(self.append(self.take(t, i), x), self.drop(t, i)))
        self.axiom(f"put_{name}", [t, i, x], implies(and_((num(0) <= i, i <= size)), and_((eq(put, more), eq(self.length(one), size)))), put)
        changed, moved = (self.call(name, *others, z) for z in (self.update(t, i, x), self.append(self.without(t, i), x)))
        self.axiom(f"update_{name}", [t, i, x], implies(within, and_((eq(changed, moved), eq(self.length(fewer), size - 1)))), changed)

    def commute(self, name: str, others: tuple[Term, ...], sort: str, *, sorts: bool) -> None:
        """What is chosen from a sorted list is what was chosen from the list, sorted: `sorted` does not swap equal elements.

        `sorts`: whether `name` is a function that sorts, `name(*others, s)`, or a comprehension that keeps some elements as they are, `name(s, *others)`.
        """
        known = self.commuting.setdefault(sort, ([], []))
        known[sorts].append((name, others))
        s = var("s", sort)
        for (choose, captured), (arrange, key) in product(*known):
            if name in (choose, arrange):
                first, last = self.call(choose, self.call(arrange, *key, s), *captured), self.call(arrange, *key, self.call(choose, s, *captured))
                self.axiom(f"sorted {choose} {arrange}", [*key, s, *captured], eq(first, last), first, last)

    def unchanged(self, name: str, params: Sequence[Term], i: Term, j: Term, ordered: Term) -> None:
        """A predicate for `s == sorted(s)`, which says that every two elements of `s`, the last of `params`, are in order.

        The solver only looks at `sorted(s)` if something else is sorted too: what is known about that is a lot to match.
        """
        *others, s = params
        self.declare(f"in_order.{name}", [p.sort for p in params], BOOL)
        holds = self.call(f"in_order.{name}", *params)
        inside = and_((num(0) <= i, i <= j, j < self.length(s)))
        self.axiom(f"in_order.{name}", params, eq(holds, quantify("forall", [i, j], implies(inside, ordered), [(self.at(s, i), self.at(s, j))])), holds)
        t = var("t", s.sort)
        self.axiom(f"in_order.{name}.sorted", [*params, t], implies(holds, eq(self.call(name, *params), s)), (holds, self.call(name, *others, t)))

    def permuted(self, name: str, others: Sequence[Term], t: Term, whole: Term, x: Term) -> None:
        """`whole`, a function of `t` and `others`, has the elements of `t` in some order."""
        i = var("i", INT)
        self.axiom(f"len_{name}", [*others, t], eq(self.length(whole), self.length(t)), whole)
        self.axiom(f"alike_{name}", [*others, t], eq(self.distinct(whole), self.distinct(t)), self.distinct(whole))
        for label, holds in ("count", self.on("count", whole, x)), ("contains", self.contains(whole, x)):
            same = self.on(label, t, x)
            self.axiom(f"{label}_{name}", [*others, t, x], eq(holds, same), holds, (same, whole))
        for label, a, b in ("element", whole, t), ("origin", t, whole):
            self.axiom(f"{label}_{name}", [*others, t, i], implies(and_((num(0) <= i, i < self.length(t))), self.contains(b, self.at(a, i))),
                       self.at(a, i) if a == whole else (self.at(a, i), whole))

    def sorted_set(self, s: Term) -> Term:
        """`sorted(s)` for a set: no element occurs twice."""
        whole = self.sorted(self.on("listed", s))
        name = f"rising.{s.sort}"
        if all(not a.label.startswith(name) for a in self.axioms):
            t, i, j = var("s", s.sort), var("i", INT), var("j", INT)
            row = self.sorted(self.on("listed", t))
            low, high = self.at(row, i), self.at(row, j)
            below = low < high if self.sets[s.sort] == INT else self.on("lt", low, high)
            self.axiom(name, [t, i, j], implies(and_((num(0) <= i, i < j, j < self.length(row))), below), (low, high), pairs=True)
        return whole

    def extremum(self, which: str, s: Term) -> Term:
        """`min(s)` or `max(s)` for a sequence of integers that is not empty."""
        name = f"{which}.{s.sort}"
        if self.elements[s.sort] != INT or s.sort == TEXT:
            raise Unsupported(f"`{which}` of anything but integers")
        if name not in self.functions:
            self.declare(name, (s.sort,), INT)
            t, i = var("s", s.sort), var("i", INT)
            best, x = self.call(name, t), self.at(t, i)
            self.axiom(f"{name}.element", [t], implies(num(0) < self.length(t), self.contains(t, best)), best)
            self.axiom(f"{name}.bound", [t, i], implies(and_((num(0) <= i, i < self.length(t))), best <= x if which == "min" else x <= best),
                       (best, x))
        return self.call(name, s)

    def number(self, text: Term) -> tuple[Term, Term]:
        """`int(text)`: whether it succeeds, and the result."""
        if "number" not in self.functions:
            self.declare("number", (TEXT,), INT)
            self.declare("numeric", (TEXT,), BOOL)
            n = var("n", INT)
            shown = self.digits(n)
            limit = self.digit_limit()
            self.axiom("number_digits", [n], implies(and_((num(0) - limit < n, n < limit)), and_((
                self.call("numeric", shown), eq(self.call("number", shown), n)))),
                self.call("numeric", shown), self.call("number", shown))
            s, i = var("s", TEXT), var("i", INT)
            size, code, value, valid = self.length(s), self.at(s, i), self.call("number", s), self.call("numeric", s)
            other = quantify("exists", [i], and_((num(0) <= i, i < size, or_((code < ord("0"), num(ord("9")) < code)))), [(code,)])
            plain = and_((num(1) <= size, size <= num(DIGITS), not_(other)))
            self.axiom("number_plain", [s], implies(plain, and_((valid, num(0) <= value))), value, valid)
            first = self.at(s, num(0))
            character = and_((eq(size, num(1)), num(ord("0")) <= first, first <= num(ord("9"))))
            self.axiom("number_character", [s], implies(character, and_((valid, eq(value, first - ord("0"))))), value, valid)
        return self.call("numeric", text), self.call("number", text)

    def opaque(self, name: str, args: Sequence[Term], sort: str) -> Term:
        """A deterministic function about which nothing is known."""
        full = f"{name}({','.join(a.sort for a in args)})"
        if full not in self.functions:
            self.declare(full, [a.sort for a in args], sort)
        return self.call(full, *args)

    # --- queries -------------------------------------------------------------------------------------------

    def relevant(self, terms: Sequence[Term], extra: Sequence[Axiom] = (), *, unfold: bool = True,
                 late: bool = True) -> tuple[list[Axiom], frozenset[str]]:
        """The axioms whose triggers can match, and every symbol used.

        The order is that in which their symbols are met on the way from the terms. So it does not depend on the other
        functions of a program, which have declared axioms too.
        """
        if self.others.axioms is not extra:                     # the same for all goals of a function
            self.others = _ByNeeds(extra)
        sources = (self.own, self.others)
        for source in sources:
            source.grow()
        known: dict[str, int] = {}
        missing: dict[tuple[int, int, int], int] = {}           # how many symbols of a set have not been met
        chosen: list[Axiom] = []
        done: set[tuple[int, int]] = set()
        waiting: Sequence[Term] = terms
        added: dict[tuple[int, int], list[int]] = {(s, i): [] for s, source in enumerate(sources) for i in source.always}
        while True:
            for used in map(uses, reversed(waiting)):
                for name in used.symbols:
                    if name in known:
                        continue
                    known[name] = len(known)
                    for s, source in enumerate(sources):
                        for i, j in source.places.get(name, ()):
                            needs = source.axioms[i].needs[j]
                            left = missing[s, i, j] = missing.get((s, i, j), len(needs)) - 1
                            if not left and (s, i) not in done:
                                # The sets are complete with their last symbol, so the order of `known` is final for them.
                                order = sorted((known[n] for n in needs), reverse=True)
                                added[s, i] = min(added.get((s, i), order), order)
            batch = [sources[s].axioms[i] for s, i in sorted(added, key=lambda at: (added[at], at))]
            found = [a for a in batch if (unfold or not a.unfolds) and (late or not a.late)]
            if not found:
                return chosen, frozenset(known)
            done.update(added)
            added = {}
            chosen += found
            waiting = [a.formula for a in found]

    def about(self, fact: Term) -> About:
        if len(self.functions) != self.declared_then:
            self.facts, self.declared_then = {}, len(self.functions)
        found = self.facts.get(id(fact))                        # equal terms can have different patterns
        if found is None:
            found = self.facts[id(fact)] = About(fact)
        return found

    def _classes(self) -> dict[str, Constructor]:
        return {case.name: case for cases in self.datatypes.values() for case in cases if case.name.startswith("class.")}

    def only_fields(self, facts: Sequence[Term], axioms: Sequence[Axiom], known: Set[str]) -> tuple[list[Term], list[Axiom]]:
        """Facts and axioms without the fields that are not among the symbols `known`. Their values are unknown then.

        Numbers stay: they cost little, and a limit for the elements of another field can be one. A value that depends on a bound variable
        stays too, since no constant stands for all that it can be.
        """
        classes = self._classes()
        other = {name for case in classes.values() for name, sort in case.fields if case.name not in known and sort not in (INT, BOOL)} - known
        hidden: dict[Term, Term] = {}

        def hide(term: Term) -> Term | None:
            case = classes.get(term.op)
            if case is None:
                return None
            constants = {*hidden.values()}
            args = [hidden.setdefault(a, app(f"{name}!{len(hidden)}", (), sort)) if name in other and a not in constants and not variables(a) else a
                    for a, (name, sort) in zip(term.args, case.fields, strict=True)]
            return None if args == [*term.args] else app(term.op, args, term.sort)

        left = [f for f in (rewrite(f, hide) for f in facts) if other.isdisjoint(symbols_of([f]))]
        return left, [a for a in axioms if other.isdisjoint(symbols_of([a.formula]))]

    def before_changes(self, facts: Sequence[Term], claim: Term) -> tuple[Term, ...]:
        """The facts, without general ones about the values that a function computed, and without computations that nothing uses.

        What a function returns or leaves behind is an equation for a new name. The general facts about that name are mostly
        what has just been proved from the others.
        """
        made: dict[Term, Term] = {}                                 # the name of each equation for one
        for fact in facts:
            if fact.op == "=" and fact.args[0] in unknowns(fact.args[:1]) and fact.args[0] not in unknowns(fact.args[1:]):
                made.setdefault(fact, fact.args[0])
        names = {*made.values()}
        kept = [f for f in facts if not _general(f) or names.isdisjoint(unknowns((f,)))]
        while True:
            used = {*unknowns((claim, *(f.args[1] if f in made else f for f in kept)))}
            left = [f for f in kept if f not in made or made[f] in used]
            if len(left) == len(kept):
                return tuple(kept)
            kept = left

    def mention(self, term: Term) -> Term:
        """A fact that says nothing about a term. An equation with a new constant would do, but Z3 removes it."""
        name = f"mentioned.{term.sort}"
        if name not in self.functions:
            self.declare(name, (term.sort,), BOOL)
        return self.call(name, term)

    def below_quantifiers(self, term: Term, hidden: bool = False, given: Sequence[Term] = ()) -> tuple[Term, ...]:
        """The parts that are below a quantifier and have no variables but `given`. `hidden`: also those that are not below one."""
        found: dict[Term, None] = {}
        seen: set[tuple[Term, bool]] = set()

        def visit(t: Term, below: bool) -> None:
            if not t.args or (t, below) in seen:
                return
            seen.add((t, below))
            if below and t.op in self.functions and {*variables(t)}.issubset(given):
                found.setdefault(t)
            else:
                for arg in t.args:
                    visit(arg, below or bool(t.bound))

        visit(term, hidden)
        return tuple(found)

    def focus(self, claim: Term) -> Callable[[Term], bool]:
        """Whether a fact is about no derived function that the claim does not mention."""
        def derived(name: str) -> bool:
            return bool(self.functions.get(name, ((), ""))[0]) and name.split(".")[0] not in _BASIC

        known = symbols_of([claim])
        return lambda fact: not any(derived(n) for n in symbols_of([fact]) - known)


def _general(fact: Term) -> bool:
    return fact.kind == "forall" or fact.op.startswith(("same.", "equal."))


def fits(sort: str, x: Term) -> Term:
    """Whether `append` keeps `x`: text holds only code points."""
    return and_((num(0) <= x, x < num(CODE_POINTS))) if sort == TEXT else TRUE


def lexicographic(left: Sequence[Term], right: Sequence[Term]) -> Term:
    """The measure `left` is smaller than `right`, which is not negative.

    If one has more components, they do not count. That is still well-founded: a component that some calls ignore grows only
    when an earlier one has become smaller.
    """
    result = not_(TRUE)
    for a, b in reversed(list(zip(left, right))):
        result = or_((and_((num(0) <= b, compare("<", a, b))), and_((eq(a, b), result))))
    return result

