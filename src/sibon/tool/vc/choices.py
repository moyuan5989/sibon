"""What the condition of a comprehension chooses: what another condition chooses too, or a part of a list in order."""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

from sibon.tool.types.ty import Ty
from sibon.tool.vc.orders import Functions
from sibon.tool.vc.terms import BOOL, INT, TRUE, Term, and_, eq, implies, ite, not_, num, or_, quantify, substitute, var, variables
from sibon.tool.vc.theory import TEXT
from sibon.tool.vc.values import Val


@dataclass(frozen=True, slots=True)
class Image:
    """The function `image.N(s, *captured)`: `[part for x in s if condition]`, or a dictionary with two parts, the key and the value."""
    x: Term
    condition: Term
    parts: tuple[Term, ...]
    captured: tuple[Term, ...]


@dataclass(frozen=True, slots=True)
class Search:
    """`bisect_left` or `bisect_right` for one type of list and of what is searched."""
    name: str
    row: str
    elem: Ty
    wanted: Val
    after: bool


class Choices:
    """Axioms about comprehensions with a condition, and about each comprehension with each search."""

    def __init__(self, arrows: Functions, images: Mapping[str, Image],
                 image: Callable[[Term, Term, Term, Sequence[Term], str], Term]) -> None:
        self.arrows, self.images, self._image = arrows, images, image
        self.theory = arrows.theory
        self.names: dict[str, bool] = {}                    # whether the program has the comprehension, or only an axiom
        self.searches: dict[str, Search] = {}
        self.inside = False
        self.seen = 0                                       # functions of the theory that `_origins` has looked at

    def comprehension(self, name: str) -> None:
        searches = tuple(self.searches.values())
        if name not in self.names:
            self.names[name] = False
            self._split(name)
            self._sum(name)
            self._origins()
            for search in searches:
                self._cut(name, search)
        if not self.inside and not self.names[name]:
            self.names[name] = True
            for other in [n for n, written in self.names.items() if written]:
                self._again(name, other)
                if other != name:
                    self._again(other, name)
            for search in searches:
                self._made(name, search)

    def image(self, source: Term, x: Term, condition: Term, parts: Sequence[Term], sort: str) -> Term:
        """A comprehension that only the axioms here use. Without the difference each of them would need another one."""
        before, self.inside = self.inside, True
        found = self._image(source, x, condition, parts, sort)
        self.inside = before
        return found

    def search(self, search: Search) -> None:
        if search.name in self.searches:
            return
        self.searches[search.name] = search
        before = tuple(self.names.items())
        self._place(search)
        for name, written in before:
            self._cut(name, search)
            if written:
                self._made(name, search)

    def _function(self, name: str) -> tuple[Term, Term, Image]:
        """The source, the list for it and any captured values, and what the list is made of."""
        found = self.images[name]
        s = var("s", self.theory.functions[name][0][0])
        return s, self.theory.call(name, s, *found.captured), found

    def _split(self, name: str) -> None:
        """Which places of the source are chosen, and what each place would give: two lists as long as the source."""
        theory = self.theory
        s, whole, f = self._function(name)
        if f.condition == TRUE:
            return
        marks = self.image(s, f.x, TRUE, (f.condition,), theory.sequence_of(BOOL))
        given = s if f.parts == (f.x,) and s.sort == whole.sort else self.image(s, f.x, TRUE, f.parts, whole.sort)
        theory.axiom(f"marks {name}", [s, *f.captured], and_((eq(whole, self._chosen(marks, given, self._origin(s))), eq(theory.length(whole), self._marked(marks, self._origin(s))))),
                     whole, late=True)

    def _again(self, name: str, first: str) -> None:
        """A comprehension over what `first` leaves of a list, `[x for x in s if p]`, if its own condition implies `p`."""
        theory = self.theory
        s, kept, p = self._function(first)
        f = self.images[name]
        if f.condition != TRUE and p.condition == TRUE and len(p.parts) == 1 and kept.sort == theory.functions[name][0][0]:
            self._through(name, first)
        if TRUE in (f.condition, p.condition) or p.parts != (p.x,) or kept.sort != s.sort or theory.functions[name][0][0] != s.sort:
            return
        captured = [var(f"d.{i}", c.sort) for i, c in enumerate(f.captured)]
        item, i = theory.at(s, var("i", INT)), var("i", INT)
        wanted = substitute(f.condition, {f.x: item, **dict(zip(f.captured, captured, strict=True))})
        lost = quantify("exists", [i], and_((num(0) <= i, i < theory.length(s), wanted, not_(substitute(p.condition, {p.x: item})))), [(item,)])
        whole = theory.call(name, kept, *captured)
        theory.axiom(f"again {name} {first}", [s, *p.captured, *captured], or_((eq(whole, theory.call(name, s, *captured)), lost)), whole, late=True)

    def _through(self, name: str, column: str) -> None:
        """What a condition chooses from a column, `[x for x in [f(y) for y in s] if p(x)]`, is `[f(y) for y in s if p(f(y))]`."""
        s, made, c = self._function(column)
        f, [item] = self.images[name], c.parts
        if c.x not in variables(item):
            return
        captured = [var(f"d.{i}", t.sort) for i, t in enumerate(f.captured)]
        given = {f.x: item, **dict(zip(f.captured, captured, strict=True))}
        whole = self.theory.call(name, made, *captured)
        direct = self.image(s, c.x, substitute(f.condition, given), [substitute(p, given) for p in f.parts], whole.sort)
        self.theory.axiom(f"through {name} {column}", [s, *c.captured, *captured], eq(whole, direct), whole, late=True)

    def _origin(self, s: Term) -> Term:
        """A number for a list, the same for lists whose places belong together, such as a list and what a comprehension makes of all its elements.

        Only such lists are compared place by place: that others happen to have the same length is no reason to look at them.
        """
        name = f"origin.{s.sort}"
        if name not in self.theory.functions:
            self.theory.declare(name, (s.sort,), INT)
            if s.sort != TEXT:
                t, x = var("s", s.sort), var("x", self.theory.elements[s.sort])
                self._same_origin("update", self.theory.update(t, var("i", INT), x), t)
        return self.theory.call(name, s)

    def _same_origin(self, label: str, made: Term, s: Term) -> None:
        self.theory.axiom(f"origin_{label}", variables(made), eq(self._origin(made), self._origin(s)), self._origin(made), late=True)

    def _origins(self) -> None:
        """What is known about the origins of columns, pairs and comprehensions that were declared since the last call."""
        theory = self.theory
        while new := [*theory.functions.items()][self.seen:]:
            self.seen += len(new)
            for name, (args, _) in new:
                made = theory.call(name, *(var(f"s.{i}", a) for i, a in enumerate(args)))
                if name.startswith("values.") and args[0] in theory.maps:
                    self._same_origin(name, made, theory.on("keys", *made.args))
                elif name.startswith("zip<"):                               # `enumerate(xs)` belongs to `xs`
                    self._same_origin(name, made, made.args[1])
                elif name in self.images and self.images[name].condition == TRUE and len(self.images[name].parts) == 1:
                    self._same_origin(name, made, made.args[0])

    def _chosen(self, marks: Term, given: Term, origin: Term) -> Term:
        """The elements of `given` at the places that are marked."""
        theory, name = self.theory, f"chosen.{given.sort}"
        if name not in theory.functions:
            theory.declare(name, (marks.sort, given.sort, INT), given.sort)
            o = var("o", INT)
            m, k, i = var("m", marks.sort), var("k", marks.sort), var("i", INT)
            s, t = var("s", given.sort), var("t", given.sort)
            one, other, size = theory.call(name, m, s, o), theory.call(name, k, t, o), theory.length(m)
            level = and_((eq(theory.length(s), size), eq(theory.length(k), size), eq(theory.length(t), size)))
            here, there = theory.at(m, i), theory.at(k, i)
            differ = or_((not_(eq(here, there)), and_((here, not_(eq(theory.at(s, i), theory.at(t, i)))))))
            inside = and_((num(0) <= i, i < size))
            theory.axiom(f"alike_{name}", [m, s, k, t, o], implies(level, or_((eq(one, other), quantify("exists", [i], and_((inside, differ)), [(here,)])))),
                         (one, other), late=True)
            if theory.elements[given.sort] == INT:                  # what is chosen and what is left out
                rest = theory.call(name, k, s, o)
                both = quantify("exists", [i], and_((inside, eq(here, there))), [(here,)])
                split = eq(theory.on("sum", one) + theory.on("sum", rest), theory.on("sum", s))
                theory.axiom(f"rest_{name}", [m, k, s, o], implies(and_((eq(theory.length(s), size), eq(theory.length(k), size))), or_((split, both))),
                             (one, rest), late=True)
            theory.axiom(f"whole_{name}", [m, s, o], implies(eq(theory.length(s), size), or_((
                eq(one, s), quantify("exists", [i], and_((inside, not_(here))), [(here,)])))), one, late=True)
        return theory.call(name, marks, given, origin)

    def _marked(self, marks: Term, origin: Term) -> Term:
        """How many places are marked."""
        theory, name = self.theory, "marked"
        if name not in theory.functions:
            theory.declare(name, (marks.sort, INT), INT)
            m, k, i, o = var("m", marks.sort), var("k", marks.sort), var("i", INT), var("o", INT)
            one, other, size = theory.call(name, m, o), theory.call(name, k, o), theory.length(m)
            here, there, inside = theory.at(m, i), theory.at(k, i), and_((num(0) <= i, i < size))
            level = eq(theory.length(k), size)
            theory.axiom("order_marked", [m, k, o], implies(level, or_((one <= other, quantify(
                "exists", [i], and_((inside, here, not_(there))), [(here,)])))), (one, other), late=True)
            theory.axiom("rest_marked", [m, k, o], implies(level, or_((eq(one + other, size), quantify(
                "exists", [i], and_((inside, eq(here, there))), [(here,)])))), (one, other), late=True)
        return theory.call(name, marks, origin)

    def _sum(self, name: str) -> None:
        """The sum with 0 for each element that is left out. Sums over lists of the same length are compared place by place."""
        theory = self.theory
        s, whole, f = self._function(name)
        if theory.elements[whole.sort] != INT or whole.sort == TEXT:
            return
        [item] = f.parts
        added = whole if f.condition == TRUE else self.image(s, f.x, TRUE, (ite(f.condition, item, num(0)),), whole.sort)
        theory.axiom(f"total {name}", [s, *f.captured], eq(theory.on("sum", whole), self._total(added, self._origin(s))), theory.on("sum", whole), late=True)
        if s.sort == whole.sort:
            theory.axiom(f"total_source {name}", [s, *f.captured], eq(theory.on("sum", s), self._total(s, self._origin(s))),
                         (theory.on("sum", whole), theory.on("sum", s)), late=True)

    def _total(self, s: Term, origin: Term) -> Term:
        theory, name = self.theory, "total"
        if name not in theory.functions:
            theory.declare(name, (s.sort, INT), INT)
            a, b, i, o = var("a", s.sort), var("b", s.sort), var("i", INT), var("o", INT)
            one, other, item = theory.call(name, a, o), theory.call(name, b, o), theory.at(a, i)
            more = quantify("exists", [i], and_((num(0) <= i, i < theory.length(a), theory.at(b, i) < item)), [(item,)])
            some = quantify("exists", [i], and_((num(0) <= i, i < theory.length(a), num(0) < item)), [(item,)])
            theory.axiom("positive_total", [a, o], or_((one <= num(0), some)), one, late=True)     # `sum_nonneg` is the other half
            theory.axiom("order_total", [a, b, o], or_((one <= other, not_(eq(theory.length(a), theory.length(b))), more)), (one, other), late=True)
        return theory.call(name, s, origin)

    def _cut(self, name: str, search: Search) -> None:
        """A condition that holds from one place of a list to another one chooses a slice."""
        theory, i = self.theory, var("i", INT)
        s, whole, f = self._function(name)
        if s.sort != search.row or f.condition == TRUE:
            return
        item, inside = theory.at(s, i), and_((num(0) <= i, i < theory.length(s)))

        def rule(label: str, part: Term, there: Term, wanted: Sequence[Term], places: Sequence[Term], given: Term = TRUE) -> None:
            made = part if f.parts == (f.x,) else self.image(part, f.x, TRUE, f.parts, whole.sort)
            differs = quantify("exists", [i], and_((inside, not_(eq(substitute(f.condition, {f.x: item}), there)))), [(item,)])
            theory.axiom(f"{label} {name}", [s, *f.captured, *wanted], implies(given, or_((eq(whole, made), differs))), (whole, *places), late=True)

        n = theory.call(search.name, s, search.wanted.term)
        rule(f"before {search.name}", theory.take(s, n), i < n, [search.wanted.term], [n])
        rule(f"behind {search.name}", theory.drop(s, n), n <= i, [search.wanted.term], [n])
        for other in tuple(self.searches.values()):
            if other.row != search.row:
                continue
            for low, high in dict.fromkeys(((search, other), (other, search))):
                last = var("last", high.wanted.term.sort)
                start, end = n if low == search else theory.call(low.name, s, low.wanted.term), theory.call(high.name, s, last)
                rule(f"between {low.name} {high.name}", theory.drop(theory.take(s, end), start), and_((start <= i, i < end)), [low.wanted.term, last],
                     [start, end], start <= end)

    def _below(self, search: Search, s: Term) -> Term:
        """The elements of a list that a search leaves in front of its place."""
        x = var("x", self.theory.elements[search.row])
        return self.image(s, x, self.arrows.values.less(Val(x, search.elem), search.wanted, not search.after), (x,), search.row)

    def _place(self, search: Search) -> None:
        """The place in a sorted list is the number of the elements below, which can be counted in the list as it was."""
        theory, s = self.theory, var("s", search.row)
        place = theory.call(search.name, self.arrows.arranged(s, search.elem), search.wanted.term)
        theory.axiom(f"number {search.name}", [s, search.wanted.term], eq(place, theory.length(self._below(search, s))), place, late=True)

    def _made(self, name: str, search: Search) -> None:
        """How many elements of a comprehension are below is how many elements of its source give such an element."""
        theory = self.theory
        s, whole, f = self._function(name)
        if whole.sort != search.row:
            return
        [item] = f.parts
        below = self.arrows.values.less(Val(item, search.elem), search.wanted, not search.after)
        count = theory.length(self._below(search, whole))
        plain = theory.sequence_of(INT) if s.sort == TEXT else s.sort
        direct = theory.length(self.image(s, f.x, and_((f.condition, below)), (f.x,), plain))
        theory.axiom(f"number_of {name} {search.name}", [s, *f.captured, search.wanted.term], eq(count, direct), count, late=True)
