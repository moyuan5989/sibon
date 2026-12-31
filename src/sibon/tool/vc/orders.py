"""Functions as values, and what is sorted or chosen by a key.

A function value is total, has no effects, and gives equal results for equal arguments (rule S417 and the obligations
of a lambda see to it), so it can be a term. `apply` says what it returns.
"""
from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace

from sibon.tool.types import ty as types
from sibon.tool.types.ty import Fn, Ty
from sibon.tool.vc.terms import INT, Term, and_, captures, eq, implies, not_, num, or_, quantify, substitute, var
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
        return Val(theory.call(name, *captured), ty)

    def _less(self, key: Val, a: Term, b: Term, element: Ty) -> Term:
        return self.values.less(self.apply(key, [Val(a, element)]), self.apply(key, [Val(b, element)]), True)

    def sorted(self, s: Term, key: Val, descending: bool) -> Term:
        """`sorted(s, key=key)`. Of elements with equal keys it is only said that they stay as they are if nothing has to move."""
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
                                                                not_(self._less(by, first, second, key.ty.params[0]))), (low, high))
            one, other = (theory.at(t, i), theory.at(t, j)) if descending else (theory.at(t, j), theory.at(t, i))
            theory.unchanged(name, [f, t], i, j, not_(self._less(by, one, other, key.ty.params[0])))
            here, following = theory.at(t, i), theory.at(t, i + 1)
            falls = self._less(by, *((here, following) if descending else (following, here)), key.ty.params[0])
            theory.axiom(f"in_order_{name}", [f, t], or_((eq(whole, t), quantify("exists", [i], and_((num(0) <= i, i + 1 < theory.length(t), falls)),
                                                                              [(here, following)]))), whole)
            theory.commute(name, (f,), s.sort, sorts=True)
        if (name, s.sort) not in self._total and key.term == self.identity(key.ty.params[0]).term:
            self._total.add((name, s.sort))
            theory.same_elements(name, [key.term], s.sort)
        return theory.call(name, key.term, s)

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
            f, t, i, j = var("f", key.term.sort), var("s", s.sort), var("i", INT), var("j", INT)
            best, by, element = theory.call(name, f, t), replace(key, term=f), key.ty.params[0]

            def better(a: Term, b: Term) -> Term:
                return self._less(by, a, b, element) if which == "min" else self._less(by, b, a, element)

            there, earlier = theory.at(t, i), theory.at(t, j)
            inside = and_((num(0) <= i, i < theory.length(t)))
            before = quantify("forall", [j], implies(and_((num(0) <= j, j < i)), better(best, earlier)), [(earlier,)])
            first = quantify("exists", [i], and_((inside, eq(there, best), before)), [(there,)])
            theory.axiom(f"element_{name}", [f, t], or_((eq(theory.length(t), num(0)), first)), best)
            theory.axiom(f"bound_{name}", [f, t, i], implies(inside, not_(better(there, best))), (best, there))
        return theory.call(name, key.term, s)

    def place(self, row: Val, x: Val, after: bool) -> Term:
        """`bisect_right(row, x)` if `after`, and `bisect_left(row, x)`.

        What is said holds also for a sequence that is not in order. It says where the search ends: between two neighbours that `x` fits between.
        """
        theory, values, elem = self.theory, self.values, types.element(row.ty)
        assert elem is not None
        x = values.coerce(x, elem)
        name = f"bisect_{'right' if after else 'left'}.{row.term.sort}"
        if name not in theory.functions:
            theory.declare(name, (row.term.sort, x.term.sort), INT)
            s, y = var("s", row.term.sort), Val(var("x", x.term.sort), elem)
            found, size = theory.call(name, s, y.term), theory.length(s)
            before, here = Val(theory.at(s, found - 1), elem), Val(theory.at(s, found), elem)
            theory.axiom(name, [s, y.term], and_((num(0) <= found, found <= size, implies(num(0) < found, values.less(before, y, not after)),
                                                 implies(found < size, values.less(y, here, after)))), found)
            if after:                                           # one more element is sorted into the others behind its equals
                rest, longer = self.arranged(s, elem), self.arranged(theory.append(s, y.term), elem)
                at = theory.call(name, rest, y.term)
                put = theory.concat(theory.append(theory.take(rest, at), y.term), theory.drop(rest, at))
                theory.axiom(f"insert_{name}", [s, y.term], eq(longer, put), (longer, at))
        return theory.call(name, row.term, x.term)

    def identity(self, ty: Ty) -> Val:
        x = var("a.0", self.theory.sort(ty))
        return self.make([x], x, Fn((ty,), ty))
