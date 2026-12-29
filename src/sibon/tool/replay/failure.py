"""What a run of a program can show about its proof obligations."""
from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from sibon.tool.source import Span


# The kinds whose obligation can have the place of the statement around the operation or the call.
_INSIDE = ("no ", "equal lengths", "exponent", "assertion", "unreachable", "precondition", "refinement", "class invariant", "disjoint", "termination", "limit")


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

    def broken(self, obligations: Sequence[Claim]) -> list[int]:
        """The positions of the obligations that this run breaks.

        CPython reports the operation that failed. The obligation can have the place of the statement around it.
        """
        found: set[int] = set()
        for claim in self.claims:
            fitting = [i for i, o in enumerate(obligations) if o.kind == claim.kind and o.text.startswith(claim.text)]
            exact = [i for i in fitting if obligations[i].span == claim.span]
            if not exact and claim.kind.startswith(_INSIDE):
                around = [i for i in fitting if contains(obligations[i].span, claim.span)]
                exact = [i for i in around if all(contains(obligations[j].span, obligations[i].span) for j in around)]
            if not exact and claim.kind in ("refinement", "class invariant"):   # a run tells only the statement that stored the value
                exact = [i for i in fitting if contains(claim.span, obligations[i].span)]
            found.update(exact)
        return sorted(found)


@dataclass(frozen=True, slots=True)
class Counterexample:
    """A call, and what CPython does. `reached`: whether calls of public methods lead to its objects, if that was tried."""
    call: str
    what: str
    reached: bool | None = None


def contains(outer: Span, inner: Span) -> bool:
    return (outer.line, outer.col) <= (inner.line, inner.col) and (inner.end_line, inner.end_col) <= (outer.end_line, outer.end_col)
