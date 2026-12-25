"""What a run of a program can show about its proof obligations."""
from __future__ import annotations

from dataclasses import dataclass

from adder.tool.source import Span


@dataclass(frozen=True, slots=True)
class Claim:
    """A proof obligation: its kind, its place, and the start of its text."""
    kind: str
    span: Span
    text: str = ""


@dataclass(frozen=True, slots=True)
class Failure:
    """Something that went wrong, and the obligations that would exclude it, the closest one first."""
    claims: tuple[Claim, ...]
    what: str

    def breaks(self, obligation: Claim) -> bool:
        return any(c.kind == obligation.kind and obligation.text.startswith(c.text) and _same_place(c, obligation)
                   for c in self.claims)


@dataclass(frozen=True, slots=True)
class Counterexample:
    """A call, and what CPython does."""
    call: str
    what: str


def _same_place(claim: Claim, obligation: Claim) -> bool:
    if claim.kind != "assertion":
        return claim.span == obligation.span
    a, b = claim.span, obligation.span                          # CPython reports the condition of an `assert`
    return (b.line, b.col) <= (a.line, a.col) and (a.end_line, a.end_col) <= (b.end_line, b.end_col)
