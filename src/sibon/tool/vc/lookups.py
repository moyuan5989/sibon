"""What depends on a dictionary or a set only at some keys stays the same when something changes at another key."""
from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass

from sibon.tool.vc.terms import Term, substitute, subterms, var, variables
from sibon.tool.vc.theory import Theory


@dataclass(frozen=True, slots=True)
class Change:
    """One key of `table`, a variable, gets another value, comes, or goes."""
    name: str
    table: Term
    key: Term
    value: tuple[Term, ...]                     # the new one, for a dictionary
    after: Term
    asked: tuple[Term, ...]                     # the keys that are looked up

    @property
    def bound(self) -> tuple[Term, ...]:
        return self.key, *self.value

    def made(self, term: Term) -> Term:
        """`term` after the change."""
        return substitute(term, {self.table: self.after})


def changes(theory: Theory, captured: Sequence[Term], terms: Sequence[Term]) -> Iterator[Change]:
    """For every dictionary and set among the variables `captured` that `terms` use only to look something up."""
    inside = {b for t in subterms(terms) for b in t.bound}
    for table in captured:
        reads = ("get.", "has.") if table.sort in theory.maps else ("in.",) if table.sort in theory.sets else None
        uses = [t for t in subterms(terms) if table in t.args]
        if reads is None or any(not t.op.startswith(reads) or t.args[0] != table or inside & {*variables(t.args[1])} for t in uses):
            continue
        asked = tuple(dict.fromkeys(t.args[1] for t in uses))
        if table.sort in theory.maps:
            key, value = (var(f"its.{name}", sort) for name, sort in zip(("key", "value"), theory.maps[table.sort], strict=True))
            yield Change("set", table, key, (value,), theory.on("set", table, key, value), asked)
        else:
            key = var("its.key", theory.sets[table.sort])
            yield Change("add", table, key, (), theory.on("add", table, key), asked)
        yield Change("without", table, key, (), theory.on("without", table, key), asked)
