"""Loops that change the elements that they go over.

`for item in items: item.price += n` changes the element of its round and no other. So the elements that are still to come are as
they were before the loop. If the new value of an element can be said in terms of its old one and of what the loop does not
change, then that holds for every element so far: `items[i].price == old(items)[i].price + n`. It is learned from one round, and
nobody has to write it as an invariant.
"""
from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass

from sibon.tool.vc.terms import Term, and_, conjuncts, eq, implies, ite, quantify, substitute, subterms, var
from sibon.tool.vc.theory import Theory

KEY, INDEX, FINAL = "key@", "i@", "final@"


@dataclass(frozen=True, slots=True)
class Elements:
    """A list, or a dictionary with its keys, before the loop and at the start of round `k`."""
    theory: Theory
    before: Term
    now: Term
    k: Term
    keys: Term | None                   # of a dictionary; a loop that changes its values leaves them alone

    @property
    def old(self) -> Term:
        return self.before if self.keys is None else self.theory.on("values", self.before)

    def among(self, whole: Term) -> Term:
        """The elements of the collection with this value."""
        return whole if self.keys is None else self.theory.on("values", whole)

    def untouched(self) -> Iterator[Term]:
        """A round changes only its own element, so after `k` rounds the others are as they were."""
        i, theory = var(INDEX, "Int"), self.theory
        old, new = self.old, self.among(self.now)
        if self.keys is not None:
            yield eq(theory.on("keys", self.now), self.keys)
        yield eq(theory.length(new), theory.length(old))
        here = theory.at(new, i)
        yield quantify("forall", [i], implies(and_((self.k <= i, i < theory.length(old))), eq(here, theory.at(old, i))), [(here,)])

    def ended(self, raw: Term, end: Term) -> Iterator[Term]:
        """What the sequences that the loop goes over have in common at the start and at the end of a round."""
        yield eq(self.theory.take(end, self.k), self.theory.take(raw, self.k))
        yield self.theory.step(end, self.k)

    def becomes(self, value: Term, meaning: Mapping[Term, Term], is_old: Callable[[Term], bool]) -> tuple[list[Term], Callable[[Term], Term]]:
        """What the element of a round is at its end, with FINAL for it, and a fact of this round in the same terms."""
        names: dict[Term, Term] = {}
        found: list[Term] = []

        def compare(new: Term, place: Term) -> None:
            if is_old(new):
                found.append(eq(place, new))
            elif new.sort in self.theory.datatypes and new.op == self.theory.datatypes[new.sort][0].name:
                for i, part in enumerate(new.args):
                    compare(part, self.theory.part(place, i))
            else:
                names.setdefault(new, place)

        def told(fact: Term) -> Term:
            return substitute(self.reduced(substitute(fact, {**meaning})), names)

        compare(self.reduced(substitute(value, {**meaning})), var(FINAL, value.sort))
        return found, told

    def rounds(self, fact: Term) -> Term:
        """A fact with FINAL for the element of round `k`, said of the collection after the loop."""
        final = var(FINAL, self.theory.elements[self.old.sort])
        return substitute(fact, {final: self.theory.at(self.among(self.now), self.k)})

    def by_key(self, learned: Term) -> Iterator[Term]:
        """What was learned for each element of a dictionary, in terms of its key."""
        if self.keys is None:
            return
        theory, key = self.theory, var(KEY, self.theory.elements[self.keys.sort])
        here = theory.on("get", self.now, key)
        of_key = {theory.at(self.keys, self.k): key, theory.at(self.old, self.k): theory.on("get", self.before, key), var(FINAL, here.sort): here}
        for fact in conjuncts(learned):
            said = substitute(fact, of_key)
            if said != fact and here in subterms([said]) and self.k not in subterms([said]) and said.kind != "forall":
                yield quantify("forall", [key], implies(theory.on("has", self.before, key), said), [(here,)])

    def reduced(self, term: Term) -> Term:
        """The term with fewer operations, and with the old element where a round reads the one that it has not changed yet."""
        theory, done = self.theory, dict[Term, Term]()
        selectors = {name: i for kinds in theory.datatypes.values() for i, (name, _) in enumerate(kinds[0].fields)}

        def simpler(t: Term) -> Term:
            if not t.args or t.kind != "app":
                return t
            first, operation = t.args[0], t.op.partition(".")[0]
            if operation in ("at", "get") and len(t.args) == 2:
                index = t.args[1]
                if first == self.now and index == (self.k if self.keys is None else theory.at(self.keys, self.k)) or \
                        self.keys is not None and first == self.among(self.now) and index == self.k:
                    return theory.at(self.old, self.k)
                if first.op.partition(".")[0] == ("update" if operation == "at" else "set") and first.args[1] == index:
                    return first.args[2]
            picks = operation in ("at", "get") or t.op in selectors and len(t.args) == 1
            if picks and first.op == "ite":
                test, then, orelse = first.args
                return ite(test, *(simpler(Term(t.op, (branch, *t.args[1:]), t.sort)) for branch in (then, orelse)))
            if t.op in selectors and len(t.args) == 1 and first.sort in theory.datatypes:
                return theory.part(first, selectors[t.op])
            return t

        def visit(t: Term) -> Term:
            if t not in done:
                args = tuple(visit(a) for a in t.args)
                patterns = tuple(tuple(visit(p) for p in pattern) for pattern in t.patterns)
                kept = all(new.op == old.op for pattern, other in zip(patterns, t.patterns, strict=True) for new, old in zip(pattern, other, strict=True))
                done[t] = simpler(Term(t.op, args, t.sort, t.kind, t.bound, patterns)) if kept else t
            return done[t]

        return visit(term)
