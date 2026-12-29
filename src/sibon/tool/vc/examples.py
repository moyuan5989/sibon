"""Definitions for calls with literal arguments, such as `total((1, 2, 3))` or `power(3, 12)`.

The solver unfolds a definition a few times only. For a literal it can be unfolded to the end: this evaluates such calls and
gives the instances of the definitions that it used. An error here could make them useless, but never false.
"""
from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence

from sibon.tool.vc.terms import (
    BOOL, FALSE, INT, TRUE, Term, add, and_, compare, eq, implies, ite, mul, not_, num, or_, rewrite, sub, substitute, subterms, truth,
    value_of, variables,
)
from sibon.tool.vc.theory import UNFOLDINGS, Axiom, Theory

MOST = 200                                      # instances for one goal
_LOWER = tuple(f".{depth}" for depth in range(UNFOLDINGS))
_ARITHMETIC: Mapping[str, Callable[[Term, Term], Term]] = {
    "+": add, "-": sub, "*": mul, "=": eq, "<": lambda a, b: compare("<", a, b), "<=": lambda a, b: compare("<=", a, b),
}


def instances(theory: Theory, terms: Iterable[Term], axioms: Sequence[Axiom]) -> list[Term]:
    """What the definitions say about the calls in `terms` that have only literals as arguments."""
    definitions = {a.formula.patterns[0][0].op: a.formula for a in axioms if a.label.startswith("definition ") and a.formula.bound}
    if not definitions:
        return []
    evaluation = _Evaluation(theory, definitions)
    for term in subterms(terms):
        if term.op in definitions and not variables(term):
            evaluation.value(term)
    return list(evaluation.used)


class _Evaluation:
    def __init__(self, theory: Theory, definitions: Mapping[str, Term]) -> None:
        self.theory = theory
        self.definitions = definitions
        self.used: dict[Term, None] = {}
        self.known: dict[Term, Term] = {}
        self.texts = {term: value for value, term in theory.texts.items()}
        self.constructors = {c.name for each in theory.datatypes.values() for c in each}

    def value(self, term: Term) -> Term:
        """The term as a literal, or simpler, or unchanged."""
        if term not in self.known:
            self.known[term] = term                             # for a call that leads back to itself
            self.known[term] = self._value(term)
        return self.known[term]

    def _value(self, t: Term) -> Term:
        if not t.args or t.kind != "app":
            return t
        if t.op in self.definitions:
            return self._call(t)
        if t.op == "ite":
            test = self.value(t.args[0])
            return self.value(t.args[1 if test == TRUE else 2]) if test in (TRUE, FALSE) else ite(test, *t.args[1:])
        if t.op in ("and", "or"):
            deciding = truth(t.op == "or")
            parts: list[Term] = []
            for arg in t.args:                                  # no further than Python goes
                parts.append(self.value(arg))
                if parts[-1] == deciding:
                    return deciding
            return and_(parts) if t.op == "and" else or_(parts)
        if t.op == "=>":
            premise = self.value(t.args[0])
            return TRUE if premise == FALSE else implies(premise, self.value(t.args[1]))
        args = [self.value(a) for a in t.args]
        if t.op == "not":
            return not_(args[0])
        if t.op in _ARITHMETIC and len(args) == 2:
            a, b = args
            if t.op == "=" and a != b and a.sort not in (INT, BOOL):
                return FALSE if self._literal(a) and self._literal(b) and self._differ(a, b) else t
            return _ARITHMETIC[t.op](a, b)
        if t.op in ("div", "mod") and (n := value_of(args[1])) and (m := value_of(args[0])) is not None and n > 0:
            return num(m // n if t.op == "div" else m % n)
        return self._part(t, args) or self._sequence(t, args) or Term(t.op, tuple(args), t.sort)

    def _call(self, t: Term) -> Term:
        args = [self.value(a) for a in t.args]
        if len(self.used) >= MOST or not all(map(self._literal, args)):
            return t
        formula = self.definitions[t.op]
        # A number is as good as the expression for it. The solver may not see that for anything larger.
        given = [new if new.sort in (INT, BOOL) else old for new, old in zip(args, t.args, strict=True)]
        params = formula.patterns[0][0].args
        instance = rewrite(substitute(formula.args[0], dict(zip(params, given, strict=True))), self._outermost)
        self.used.setdefault(instance)
        call = Term(t.op, tuple(given), t.sort)
        equation = instance.args[1] if instance.op == "=>" else instance
        return self.value(equation.args[1]) if equation.op == "=" and equation.args[0] == call else call

    def _outermost(self, t: Term) -> Term | None:
        """`f`, where a definition has the `f` that can be unfolded less often. They are equal."""
        name = t.op[:-2]
        return Term(name, t.args, t.sort) if t.op.endswith(_LOWER) and name in self.definitions else None

    def _literal(self, t: Term) -> bool:
        if t.kind != "app":
            return False
        if t.sort in (INT, BOOL):
            return value_of(t) is not None or t in (TRUE, FALSE)
        return t in self.texts or (t.op in self.constructors or t.op in (f"nil.{t.sort}", f"append.{t.sort}")) and all(map(self._literal, t.args))

    def _differ(self, a: Term, b: Term) -> bool:
        """Whether two literals are certain to have different values."""
        first, second = self._elements(a), self._elements(b)
        if first is not None and second is not None:
            return len(first) != len(second) or any(self._differ(x, y) for x, y in zip(first, second, strict=True))
        if a.sort in (INT, BOOL):
            return a != b
        return a.op in self.constructors and b.op in self.constructors and (
            a.op != b.op or any(self._differ(x, y) for x, y in zip(a.args, b.args, strict=True)))

    def _elements(self, t: Term) -> list[Term] | None:
        found: list[Term] = []
        while t.op == f"append.{t.sort}":
            found.append(t.args[1])
            t = t.args[0]
        if t in self.texts:
            return [num(ord(c)) for c in self.texts[t]] + found[::-1]
        return found[::-1] if t.op == f"nil.{t.sort}" else None

    def _part(self, t: Term, args: Sequence[Term]) -> Term | None:
        """A field of an object, or the test for its class."""
        if len(args) != 1 or args[0].op not in self.constructors:
            return None
        whole = args[0]
        for constructor in self.theory.datatypes[whole.sort]:
            if t.op == f"(_ is |{constructor.name}|)":
                return truth(whole.op == constructor.name)
            for (name, _), field in zip(constructor.fields, whole.args, strict=False):
                if t.op == name and whole.op == constructor.name:
                    return field
        return None

    def _sequence(self, t: Term, args: Sequence[Term]) -> Term | None:
        """An operation on a sequence whose elements are written out."""
        name, _, sort = t.op.partition(".")
        items = self._elements(args[0]) if sort == args[0].sort else None
        if items is None:
            return None
        n = value_of(args[1]) if len(args) == 2 else None
        if name == "len":
            return num(len(items))
        if name == "at" and n is not None and 0 <= n < len(items):
            return items[n]
        if name in ("take", "drop") and n is not None and 0 <= n <= len(items):
            return self._made(sort, items[:n] if name == "take" else items[n:])
        if name == "concat" and (others := self._elements(args[1])) is not None:
            return self._made(sort, items + others)
        return None

    def _made(self, sort: str, items: Sequence[Term]) -> Term:
        made = self.theory.nil(sort)
        for item in items:
            made = self.theory.append(made, item)
        return made
