"""Equal comprehensions, round by round.

`[f(x) for x in s if p(x)] == [g(y) for y in t if q(y)]` holds if `s == t` and if, for any element, `p` and `q` give the same and so
do `f` and `g`. As claims of their own these are much easier for the solver than the whole. The steps are only a way to a proof:
the last one is the claim itself, from the equality of the comprehensions.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence

from sibon.tool.vc.choices import Image
from sibon.tool.vc.module import Context
from sibon.tool.vc.terms import INT, TRUE, Term, and_, app, conjuncts, eq, num, substitute
from sibon.tool.vc.theory import Axiom, Theory

MOST = 100                                      # definitions in the place of names, for one claim

type Claim = tuple[tuple[Term, ...], Term]


def steps(context: Context, facts: Sequence[Term], claim: Term, axioms: Sequence[Axiom]) -> list[Claim]:
    """Claims from which the claim follows, each with its facts. There are none if it is not about two comprehensions."""
    if len(claim.args) != 2 or not claim.op.startswith(("=", "equal.", "same.")):
        return []
    names = _Names(context.theory, context.images, facts, axioms)
    pairs: dict[tuple[Term, Term], None] = {}
    names.differences(*claim.args, pairs)
    found: list[Claim] = []
    known = tuple(facts)
    for one, other in pairs:
        found += _rounds(context, known, one, other)
        known = *known, eq(one, other)
    return [*found, (known, claim)] if found else []


def _rounds(context: Context, facts: tuple[Term, ...], one: Term, other: Term) -> list[Claim]:
    theory = context.theory
    found: list[Claim] = []
    first, second = context.images[one.op], context.images[other.op]
    s, t = one.args[0], other.args[0]
    if s != t:
        found.append((facts, theory.equal(s, t)))
    i = context.fresh("round", INT)
    x = theory.at(s, i)
    facts = *facts, eq(s, t), and_((num(0) <= i, i < theory.length(s))), eq(theory.at(t, i), x)

    def of(image: Image, call: Term, part: Term) -> Term:
        return substitute(part, {image.x: x, **dict(zip(image.captured, call.args[1:], strict=True))})

    chosen = of(first, one, first.condition)
    found += _claims(facts, _same(theory, chosen, of(second, other, second.condition)))
    for a, b in zip(first.parts, second.parts, strict=True):
        found += _claims((*facts, chosen), _same(theory, of(first, one, a), of(second, other, b)))
    return found


def _claims(facts: tuple[Term, ...], claim: Term) -> list[Claim]:
    return [(facts, each) for each in conjuncts(claim) if each != TRUE]


def _same(theory: Theory, a: Term, b: Term) -> Term:
    """Whether two values are the same, also in the order of their elements. A tuple is compared item by item."""
    cases = theory.datatypes.get(a.sort, ())
    if a == b:
        return TRUE
    if len(cases) == 1 and cases[0].name in (a.op, b.op):
        items = [[v.args[n] if v.op == cases[0].name else app(field, (v,), sort) for v in (a, b)] for n, (field, sort) in enumerate(cases[0].fields)]
        return and_(_same(theory, *pair) for pair in items)
    return theory.equal(a, b) if a.sort in theory.elements else eq(a, b)


class _Names:
    """What the names in a claim stand for, by the equations among the facts and by the definitions of functions."""

    def __init__(self, theory: Theory, images: Mapping[str, Image], facts: Sequence[Term], axioms: Sequence[Axiom]) -> None:
        self.images = images
        self.left = MOST
        self.equations: dict[Term, Term] = {}
        for fact in facts:
            if fact.op == "=" and fact.args[0].kind == "app" and not fact.args[0].args:
                self.equations.setdefault(fact.args[0], fact.args[1])
        self.definitions: dict[tuple[str, str], Term] = {}
        for axiom in axioms:
            if axiom.label.startswith("definition ") and axiom.formula.bound and not axiom.unfolds:
                self.definitions.setdefault(_key(axiom.formula.patterns[0][0]), axiom.formula)
        self.fields = {field: (cases[0].name, n) for cases in theory.datatypes.values() if len(cases) == 1 for n, (field, _) in enumerate(cases[0].fields)}

    def differences(self, a: Term, b: Term, pairs: dict[tuple[Term, Term], None]) -> None:
        """The comprehensions in which two values differ. Both are followed as long as they are made by the same operation."""
        a, b = self.meant(a), self.meant(b)
        if a == b:
            return
        if a.op in self.images and b.op in self.images:
            if a.sort == b.sort and a.args[0].sort == b.args[0].sort:
                pairs.setdefault((a, b))
        elif a.op == b.op and len(a.args) == len(b.args):
            for one, other in zip(a.args, b.args, strict=True):
                self.differences(one, other, pairs)

    def meant(self, term: Term) -> Term:
        while self.left and (known := self._known(term)) is not None:
            self.left -= 1
            term = known
        return term

    def _known(self, term: Term) -> Term | None:
        if term.op in self.images or term.kind != "app":
            return None
        if not term.args:
            return self.equations.get(term)
        if (definition := self.definitions.get(_key(term))) is not None:
            pattern, call = definition.patterns[0][0], term
            if not pattern.op.startswith("fn."):
                pattern, call = pattern.args[0], term.args[0]
            body = definition.args[0]
            equation = body.args[1] if body.op == "=>" else body
            return substitute(equation.args[1], dict(zip(pattern.args, call.args, strict=True))) if equation.op == "=" else None
        if term.op in self.fields:
            name, n = self.fields[term.op]
            whole = self.meant(term.args[0])
            return whole.args[n] if whole.op == name else None if whole == term.args[0] else app(term.op, (whole,), term.sort)
        return None


def _key(term: Term) -> tuple[str, str]:
    return ("", term.op) if term.op.startswith("fn.") or not term.args else (term.op, term.args[0].op)
