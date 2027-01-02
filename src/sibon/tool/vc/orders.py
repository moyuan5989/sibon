"""Functions as values, and what is sorted or chosen by a key.

A function value is total, has no effects, and gives equal results for equal arguments (rule S417 and the obligations
of a lambda see to it), so it can be a term. `apply` says what it returns.
"""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace

from sibon.tool.types import ty as types
from sibon.tool.types.ty import Fn, Ty
from sibon.tool.vc.lookups import changes
from sibon.tool.vc.terms import BOOL, INT, Term, and_, captures, eq, implies, ite, not_, num, or_, quantify, substitute, var
from sibon.tool.vc.theory import TEXT, Theory
from sibon.tool.vc.values import Val, Values


@dataclass(frozen=True, slots=True)
class Function:
    """What `function.N` returns, for its parameters and the values that it captures."""
    params: tuple[Term, ...]
    captured: tuple[Term, ...]
    result: Term


class Functions:
    def __init__(self, values: Values) -> None:
        self.values = values
        self.theory: Theory = values.theory
        self.made: dict[str, Function] = {}
        self._names: dict[tuple[str, tuple[Term, ...], Term], str] = {}
        self._total: set[tuple[str, str]] = set()                   # what sorts by the elements themselves
        self._plain: dict[tuple[str, bool], tuple[str, Term]] = {}  # the same, with the function that returns its argument
        self._keyed: dict[str, tuple[Val, bool]] = {}               # what sorts by a key
        self._columns: dict[str, tuple[str, Term, Term, tuple[Term, ...]]] = {}     # comprehensions without a condition
        self._related: set[tuple[str, str]] = set()
        self._matched: set[tuple[str, str, bool]] = set()
        self._moved: set[tuple[str, str]] = set()

    def apply(self, function: Val, args: Sequence[Val]) -> Val:
        assert isinstance(function.ty, Fn)
        given = [self.values.coerce(a, t).term for a, t in zip(args, function.ty.params, strict=True)]
        return Val(self.theory.on("apply", function.term, *given), function.ty.result)

    def make(self, params: Sequence[Term], result: Term, ty: Fn) -> Val:
        """The function that maps `params` to `result`. Functions with the same body are the same function."""
        theory = self.theory
        sort = theory.sort(ty)
        captured = {t: var(f"c.{i}", t.sort) for i, t in enumerate(captures((result,), params))}
        own = {t: var(f"a.{i}", t.sort) for i, t in enumerate(params)}
        body = substitute(result, captured | own)
        key = sort, tuple(captured.values()), body
        name = self._names.get(key)
        if name is None:
            name = self._names[key] = f"function.{len(self._names)}"
            self.made[name] = Function(tuple(own.values()), tuple(captured.values()), body)
            theory.declare(name, [t.sort for t in captured], sort)
            applied = theory.on("apply", theory.call(name, *captured.values()), *own.values())
            theory.axiom(f"result {name}", [*captured.values(), *own.values()], eq(applied, body), applied)
            self._keys_change()
        return Val(theory.call(name, *captured), ty)

    def _less(self, key: Val, a: Term, b: Term, element: Ty) -> Term:
        return self.values.less(self.apply(key, [Val(a, element)]), self.apply(key, [Val(b, element)]), True)

    def sorted(self, s: Term, key: Val, descending: bool) -> Term:
        """`sorted(s, key=key)`. Elements with equal keys keep their order: `was` says where the elements of the result were."""
        theory = self.theory
        assert isinstance(key.ty, Fn) and s.sort != TEXT
        name = f"sorted_{'down' if descending else 'up'}.{key.term.sort}"
        if name not in theory.functions:
            theory.declare(name, (key.term.sort, s.sort), s.sort)
            f, t, i, j = var("f", key.term.sort), var("s", s.sort), var("i", INT), var("j", INT)
            x = var("x", theory.elements[s.sort])
            whole, by = theory.call(name, f, t), replace(key, term=f)
            theory.permuted(name, [f], t, whole, x)
            low, high = theory.at(whole, i), theory.at(whole, j)
            first, second = (low, high) if descending else (high, low)
            theory.axiom(f"order_{name}", [f, t, i, j], implies(and_((num(0) <= i, i <= j, j < theory.length(t))),
                                                                not_(self._less(by, first, second, key.ty.params[0]))), (low, high), pairs=True)
            one, other = (theory.at(t, i), theory.at(t, j)) if descending else (theory.at(t, j), theory.at(t, i))
            theory.unchanged(name, [f, t], i, j, not_(self._less(by, one, other, key.ty.params[0])))
            here, following = theory.at(t, i), theory.at(t, i + 1)
            falls = self._less(by, *((here, following) if descending else (following, here)), key.ty.params[0])
            theory.axiom(f"in_order_{name}", [f, t], or_((eq(whole, t), quantify("exists", [i], and_((num(0) <= i, i + 1 < theory.length(t), falls)),
                                                                              [(here, following)]))), whole)
            element = key.ty.params[0]
            theory.declare(f"was.{name}", (key.term.sort, s.sort, INT), INT)
            earlier, later = (theory.call(f"was.{name}", f, t, n) for n in (i, j))
            theory.axiom(f"was_{name}", [f, t, i], implies(and_((num(0) <= i, i < theory.length(t))),
                                                            and_((num(0) <= earlier, earlier < theory.length(t), eq(theory.at(t, earlier), low)))), earlier, late=True)
            theory.axiom(f"stable_{name}", [f, t, i, j], implies(and_((num(0) <= i, i < j, j < theory.length(t))),
                                                                or_((self._less(by, second, first, element), earlier < later))), (low, high), late=True, pairs=True)
            self._one_more_or_less(name, by, descending)
            self._first(name, [f, t], theory.at(whole, num(0)), t, lambda a, b: self._less(by, *((b, a) if descending else (a, b)), element))
            theory.commute(name, (f,), s.sort, sorts=True)
            self._keyed[name] = by, descending
            self._relate()
        if (name, s.sort) not in self._total and key.term == self.identity(key.ty.params[0]).term:
            self._total.add((name, s.sort))
            elem = key.ty.params[0]

            def less(a: Term, b: Term) -> Term:
                return self.values.less(Val(b if descending else a, elem), Val(a if descending else b, elem), True)

            theory.same_elements(name, [key.term], s.sort, less)
            self._plain[s.sort, descending] = name, key.term
            self._relate()
        return theory.call(name, key.term, s)

    def _one_more_or_less(self, name: str, by: Val, descending: bool) -> None:
        """What a list is sorted to when an element goes or comes last. `now.…(f, s, i)`: where the element `s[i]` is in the sorted list."""
        theory = self.theory
        assert isinstance(by.ty, Fn)
        key, sort = theory.functions[name][0]
        s, i, j, x = var("s", sort), var("i", INT), var("j", INT), var("x", theory.elements[sort])
        now, size = f"now.{name}", theory.length(s)
        theory.declare(now, (key, sort, INT), INT)
        whole, place = theory.call(name, by.term, s), theory.call(now, by.term, s, i)
        inside = and_((num(0) <= i, i < size))
        theory.axiom(f"now_{name}", [by.term, s, i], implies(inside, and_((
            num(0) <= place, place < size, eq(theory.at(whole, place), theory.at(s, i)),
            implies(theory.distinct(s), eq(theory.first(whole, theory.at(s, i)), place))))), place)
        less = theory.call(name, by.term, theory.concat(theory.take(s, i), theory.drop(s, j)))
        theory.axiom(f"gone_{name}", [by.term, s, i, j], implies(and_((inside, eq(j, i + 1))), eq(less, theory.without(whole, place))), less)
        longer = theory.append(s, x)
        more, last = theory.call(name, by.term, longer), theory.call(now, by.term, longer, size)
        following = theory.at(whole, last)
        before = self._less(by, *((following, x) if descending else (x, following)), by.ty.params[0])
        put = theory.concat(theory.append(theory.take(whole, last), x), theory.drop(whole, last))
        theory.axiom(f"last_{name}", [by.term, s, x], and_((
            num(0) <= last, last <= size, or_((and_((eq(last, size), eq(more, theory.append(whole, x)))), and_((last < size, before, eq(more, put))))))), more)

    def _keys_change(self) -> None:
        """Sorted by what a dictionary says: if it changes at one key, all other elements stay in the same order."""
        theory = self.theory
        for made, function in self.made.items():
            arrow = theory.functions[made][1]
            for name, (by, descending) in self._keyed.items():
                key, sort = theory.functions[name][0]
                if key != arrow or (made, name) in self._moved:
                    continue
                self._moved.add((made, name))
                s, i = var("s", sort), var("i", INT)
                f, item = theory.call(made, *function.captured), theory.at(s, i)
                whole = theory.call(name, f, s)
                for change in changes(theory, function.captured, (function.result,)):
                    later = change.made(whole)
                    asked = or_(tuple(eq(substitute(k, {function.params[0]: item}), change.key) for k in change.asked))
                    hit = quantify("exists", [i], and_((num(0) <= i, i < theory.length(s), asked)), [(item,)])
                    bound = [s, *change.bound, *function.captured]
                    theory.axiom(f"elsewhere {made} {name} {change.name}", bound, or_((hit, eq(later, whole))), later)
                    if change.asked == function.params:
                        where, x = theory.first(s, change.key), change.key
                        rest, place = theory.without(whole, theory.call(f"now.{name}", f, s, where)), theory.call(f"now.{name}", change.made(f), s, where)
                        assert isinstance(by.ty, Fn)
                        size, following, new = theory.length(rest), theory.at(rest, place), replace(by, term=change.made(f))
                        ahead = not_(self._less(new, *((x, following) if descending else (following, x)), by.ty.params[0]))
                        put = theory.concat(theory.append(theory.take(rest, place), x), theory.drop(rest, place))
                        theory.axiom(f"moved {made} {name} {change.name}", bound, implies(and_((theory.distinct(s), theory.contains(s, x))), and_((
                            num(0) <= place, place <= size,
                            or_((and_((eq(place, size), eq(later, theory.append(rest, x)))), and_((place < size, ahead, eq(later, put)))))))), later)

    def column(self, name: str, source: str, x: Term, item: Term, captured: tuple[Term, ...]) -> None:
        """A comprehension `[item for x in s]`, the function `name` of `s` and what it captures."""
        self._columns[name] = source, x, item, captured
        self._relate()

    def _relate(self) -> None:
        """`[n for _, n in sorted((f(n), n) for n in s)]` is `sorted(s, key=lambda n: (f(n), n))`.

        More general: the items of a sorted list are the sorted items, if the key of an item is the element that it comes from.
        """
        theory = self.theory
        for name, (source, x, item, captured) in self._columns.items():
            for by, (key, descending) in self._keyed.items():
                plain = self._plain.get((source, descending))
                assert isinstance(key.ty, Fn)
                if plain is None or (name, by) in self._related or [x.sort, item.sort] != [theory.sort(t) for t in (key.ty.result, key.ty.params[0])]:
                    continue
                self._related.add((name, by))
                arrange, itself = plain
                items = theory.functions[name][1]
                s, t, i = var("s", source), var("t", items), var("i", INT)
                here = theory.at(s, i)
                back = self.apply(key, [Val(substitute(item, {x: here}), key.ty.params[0])]).term
                other = quantify("exists", [i], and_((num(0) <= i, i < theory.length(s), not_(eq(back, here)))), [(here,)])
                first, last = theory.call(name, theory.call(arrange, itself, s), *captured), theory.call(by, key.term, t)
                same = theory.equal(t, theory.call(name, s, *captured))
                theory.axiom(f"sorted_items {name} {by}", [s, *captured, key.term, t], or_((eq(first, last), not_(same), other)), (first, last), late=True)
        self._match()
        self._keys_change()

    def _match(self) -> None:
        """`[n for _, n in sorted((-f(n), n) for n in s)]` is `sorted(sorted(s), key=f, reverse=True)`.

        More general: a column of a sorted list is what another list is sorted to by a key, if every two rows are in the same order as their
        items are there. Items with equal keys are in the order in which they were.
        """
        theory = self.theory
        for name, (source, x, item, captured) in self._columns.items():
            for by, (key, descending) in self._keyed.items():
                assert isinstance(key.ty, Fn)
                elem = key.ty.params[0]
                for falling in (False, True):
                    plain = self._plain.get((source, falling))
                    if plain is None or (name, by, falling) in self._matched or item.sort != theory.sort(elem) or by == plain[0]:
                        continue
                    self._matched.add((name, by, falling))
                    arrange, itself = plain
                    of_rows = self._keyed[arrange][0].ty
                    assert isinstance(of_rows, Fn)
                    row = of_rows.params[0]
                    s, t, i, j = var("s", source), var("t", theory.functions[name][1]), var("i", INT), var("j", INT)
                    one, other = theory.at(s, i), theory.at(s, j)

                    def above(a: Term, b: Term) -> Term:
                        """Whether the row `a` comes before `b`."""
                        return self.values.less(Val(b if falling else a, row), Val(a if falling else b, row), True)

                    def before(a: Term, b: Term) -> Term:
                        """Whether the item of the row `a` comes before the one of `b`."""
                        p, q = (substitute(item, {x: r}) for r in (a, b))
                        ahead, behind = self._less(key, p, q, elem), self._less(key, q, p, elem)
                        if descending:
                            ahead, behind = behind, ahead
                        return or_((ahead, and_((not_(behind), theory.first(t, p) < theory.first(t, q)))))

                    first, last = theory.call(name, theory.call(arrange, itself, s), *captured), theory.call(by, key.term, t)
                    foreign = quantify("exists", [i], and_((num(0) <= i, i < theory.length(s), not_(theory.contains(t, substitute(item, {x: one}))))), [(one,)])
                    alike = or_((and_((above(one, other), before(one, other))), and_((above(other, one), before(other, one)))))
                    unlike = quantify("exists", [i, j], and_((num(0) <= i, i < j, j < theory.length(s), not_(alike))), [(one, other)])
                    theory.axiom(f"sorted_column {name} {by} {arrange}", [s, *captured, key.term, t],
                                 or_((eq(first, last), not_(eq(theory.length(s), theory.length(t))), foreign, unlike)), (first, last), late=True)

    def arranged(self, s: Term, elem: Ty) -> Term:
        """`sorted(s)`."""
        plain = self.theory.elements[s.sort] in (INT, TEXT)
        return self.theory.sorted(s) if plain else self.sorted(s, self.identity(elem), False)

    def extremum(self, which: str, s: Term, key: Val) -> Term:
        """`min(s, key=key)` or `max(s, key=key)` for a sequence that is not empty: the first of the best elements."""
        theory = self.theory
        assert isinstance(key.ty, Fn) and s.sort != TEXT
        name = f"{which}_by.{key.term.sort}"
        if name not in theory.functions:
            theory.declare(name, (key.term.sort, s.sort), theory.elements[s.sort])
            f, t = var("f", key.term.sort), var("s", s.sort)
            best, by, element = theory.call(name, f, t), replace(key, term=f), key.ty.params[0]

            def better(a: Term, b: Term) -> Term:
                return self._less(by, a, b, element) if which == "min" else self._less(by, b, a, element)

            self._first(name, [f, t], best, t, better)
        return theory.call(name, key.term, s)

    def _first(self, name: str, params: list[Term], best: Term, s: Term, better: Callable[[Term, Term], Term]) -> None:
        """`best` is the first of the best elements of `s`. So `min(s, key=f)` and `sorted(s, key=f)[0]` are the same."""
        theory, i, j = self.theory, var("i", INT), var("j", INT)
        there, earlier = theory.at(s, i), theory.at(s, j)
        inside = and_((num(0) <= i, i < theory.length(s)))
        before = quantify("forall", [j], implies(and_((num(0) <= j, j < i)), better(best, earlier)), [(earlier,)])
        first = quantify("exists", [i], and_((inside, eq(there, best), before)), [(there,)])
        theory.axiom(f"element_{name}", params, or_((eq(theory.length(s), num(0)), first)), best)
        theory.axiom(f"bound_{name}", [*params, i], implies(inside, not_(better(there, best))), (best, there))

    def place(self, row: Val, x: Val, after: bool) -> Term:
        """`bisect_right(row, x)` if `after`, and `bisect_left(row, x)`.

        What is said holds also for a sequence that is not in order. It says where the search ends: between two neighbours that `x` fits between.
        """
        theory, values, elem = self.theory, self.values, types.element(row.ty)
        assert elem is not None
        whole = not types.begins(x.ty, elem)                        # and not the first elements of a tuple
        x = values.coerce(x, elem) if whole else x
        name = f"bisect_{'right' if after else 'left'}.{row.term.sort}{'' if whole else f'.{x.term.sort}'}"
        if name not in theory.functions:
            theory.declare(name, (row.term.sort, x.term.sort), INT)
            s, y = var("s", row.term.sort), Val(var("x", x.term.sort), x.ty)
            found, size = theory.call(name, s, y.term), theory.length(s)
            before, here = Val(theory.at(s, found - 1), elem), Val(theory.at(s, found), elem)
            theory.axiom(name, [s, y.term], and_((num(0) <= found, found <= size, implies(num(0) < found, values.less(before, y, not after)),
                                                 implies(found < size, values.less(y, here, after)))), found)
            if after and whole:                                 # one more element is sorted into the others behind its equals
                rest, longer = self.arranged(s, elem), self.arranged(theory.append(s, y.term), elem)
                at = theory.call(name, rest, y.term)
                put = theory.concat(theory.append(theory.take(rest, at), y.term), theory.drop(rest, at))
                theory.axiom(f"insert_{name}", [s, y.term], eq(longer, put), (longer, at))
        return theory.call(name, row.term, x.term)

    def is_heap(self, row: Val) -> Term:
        return self._heap("is_heap", row)

    def pushed(self, row: Val, x: Val) -> Val:
        elem = types.element(row.ty)
        assert elem is not None
        return Val(self._heap("heappush", row, self.values.coerce(x, elem).term), row.ty)

    def popped(self, row: Val) -> Val:
        """The rest of a list that is not empty. The first element is taken, also if the list is not a heap."""
        return Val(self._heap("heappop", row), row.ty)

    def heapified(self, row: Val) -> Val:
        return Val(self._heap("heapify", row), row.ty)

    def _heap(self, function: str, row: Val, *others: Term) -> Term:
        """What the functions of `heapq` leave in a list. Only the first place of a heap is known; the others are up to Python."""
        theory, values, elem, sort = self.theory, self.values, types.element(row.ty), row.term.sort
        assert elem is not None
        name = f"is_heap.{sort}"
        if name not in theory.functions:
            theory.declare(name, (sort,), BOOL)
            theory.declare(f"heappush.{sort}", (sort, theory.elements[sort]), sort)
            theory.declare(f"heappop.{sort}", (sort,), sort)
            theory.declare(f"heapify.{sort}", (sort,), sort)
            s, x, y, i, j = var("s", sort), var("x", theory.elements[sort]), var("y", theory.elements[sort]), var("i", INT), var("j", INT)
            more, rest, made = theory.call(f"heappush.{sort}", s, x), theory.call(f"heappop.{sort}", s), theory.call(f"heapify.{sort}", s)
            size, first = theory.length(s), theory.at(s, num(0))

            def heap(t: Term) -> Term:
                return theory.call(name, t)

            def count(t: Term, z: Term) -> Term:
                return theory.on("count", t, z)

            def one(z: Term) -> Term:
                return ite(eq(z, y), num(1), num(0))

            def less(a: Term, b: Term) -> Term:
                return values.less(Val(a, elem), Val(b, elem), True)

            def rule(label: str, params: list[Term], claim: Term, *patterns: Term | tuple[Term, ...]) -> None:
                theory.axiom(f"{label}.{sort}", params, claim, *patterns)

            has, inside, there = theory.contains, and_((num(0) <= i, i < size)), theory.at(s, i)
            rule("heap_first", [s, i], implies(and_((heap(s), inside)), not_(less(there, first))), (heap(s), there))
            rule("heap_least", [s, y], implies(and_((heap(s), has(s, y))), not_(less(y, first))), (heap(s), has(s, y)))
            child = or_((eq(i, j + j + 1), eq(i, j + j + 2)))
            wrong = quantify("exists", [i, j], and_((num(0) <= j, child, i < size, less(there, theory.at(s, j)))), [(there, theory.at(s, j))])
            rule("heap_made", [s], or_((heap(s), wrong)), heap(s))
            rule("heap_take", [s, i], implies(and_((heap(s), num(0) <= i, i <= size)), heap(theory.take(s, i))), heap(theory.take(s, i)))

            rule("heappush_len", [s, x], and_((eq(theory.length(more), size + 1), has(more, x))), more)
            rule("heappush_count", [s, x, y], eq(count(more, y), count(s, y) + one(x)), count(more, y))
            rule("heappush_contains", [s, x, y], eq(has(more, y), or_((has(s, y), eq(x, y)))), has(more, y), (has(s, y), more))
            rule("heappush_heap", [s, x], implies(heap(s), heap(more)), heap(more), (heap(s), more))
            rule("heappush_element", [s, x, i], implies(and_((num(0) <= i, i <= size)), or_((has(s, theory.at(more, i)), eq(theory.at(more, i), x)))),
                 theory.at(more, i))
            rule("heappush_origin", [s, x, i], implies(inside, has(more, there)), (there, more))

            filled = num(0) < size
            rule("heappop_len", [s], implies(filled, eq(theory.length(rest), size - 1)), rest)
            rule("heappop_count", [s, y], implies(filled, eq(count(rest, y), count(s, y) - one(first))), count(rest, y))
            rule("heappop_contains", [s, y], implies(and_((filled, has(rest, y))), has(s, y)), has(rest, y))
            rule("heappop_left", [s, y], implies(and_((filled, has(s, y))), or_((eq(y, first), has(rest, y)))), (has(s, y), rest))
            rule("heappop_heap", [s], implies(and_((filled, heap(s))), heap(rest)), heap(rest), (heap(s), rest))
            rule("heappop_element", [s, i], implies(and_((num(0) <= i, i < size - 1)), has(s, theory.at(rest, i))), theory.at(rest, i))
            rule("heappop_origin", [s, i], implies(inside, or_((eq(there, first), has(rest, there)))), (there, rest))

            theory.permuted(f"heapify.{sort}", [], s, made, y)
            rule("heapify_heap", [s], heap(made), made)
            if theory.elements[sort] == INT:
                def total(t: Term) -> Term:
                    return theory.on("sum", t)

                rule("heappush_sum", [s, x], eq(total(more), total(s) + x), total(more))
                rule("heappop_sum", [s], implies(filled, eq(total(rest), total(s) - first)), total(rest))
                rule("heapify_sum", [s], eq(total(made), total(s)), total(made))

            def arranged(t: Term) -> Term:
                return self.arranged(t, elem)

            rule("heappush_sorted", [s, x], eq(arranged(more), arranged(theory.append(s, x))), arranged(more))
            rule("heappop_sorted", [s], implies(and_((filled, heap(s))), and_((eq(theory.at(arranged(s), num(0)), first),
                                                                               eq(arranged(rest), theory.drop(arranged(s), num(1)))))),
                 (arranged(s), rest), arranged(rest))
            rule("heapify_sorted", [s], eq(arranged(made), arranged(s)), arranged(made))
        return theory.call(f"{function}.{sort}", row.term, *others)

    def identity(self, ty: Ty) -> Val:
        x = var("a.0", self.theory.sort(ty))
        return self.make([x], x, Fn((ty,), ty))
