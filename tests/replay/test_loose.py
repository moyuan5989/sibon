"""Outcomes that a contract allows besides the real one."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, run_contracts

HEADER = "# sibon: 2027\nfrom dataclasses import dataclass\nfrom sibon import SPEC, Mut, ensures, mutating, old, raises\n\n"


def loose(text: str, name: str = "f") -> str | None:
    src = SourceFile("program.py", HEADER + text)
    assert [d.render() for d in check(src)] == []
    outcome = run_contracts(src, [name])[name]
    assert outcome.runs and not outcome.failures
    return None if outcome.loose is None else f"{outcome.loose.call}: {outcome.loose.what}"


LARGEST = "def f(xs: tuple[int, ...]) -> int:\n    if SPEC:\n        raises(ValueError, len(xs) == 0)\n        ensures(lambda r: {})\n" \
    "    if len(xs) == 0:\n        raise ValueError\n    return max(xs)\n"
CLEAR = "def f(xs: Mut[list[int]]) -> None:\n    if SPEC:\n        ensures({})\n    xs.clear()\n"
TAKE = """@dataclass(slots=True)
class Box:
    n: int
    @mutating
    def take(self, k: int) -> None:
        if SPEC:
            raises(ValueError, k > self.n{})
            ensures(self.n == old(self.n) - k)
        if k > self.n:
            raise ValueError
        self.n -= k
"""


@pytest.mark.parametrize(("text", "name", "found"), [
    (LARGEST.format("all(x <= r for x in xs)"), "f", "f((0,)): returns 0; the contract also allows 1"),
    (LARGEST.format("all(x <= r for x in xs) and r in xs"), "f", None),
    (CLEAR.format("len(xs) <= len(old(xs))"), "f", "f([0]): leaves xs = []; the contract also allows xs = [0]"),
    (CLEAR.format("len(xs) == 0"), "f", None),
    (TAKE.format(""), "Box.take", "Box.take(Box(n=0), 1): raises ValueError() and leaves self = Box(n=0); the contract also allows self = Box(n=1)"),
    (TAKE.format(", then=self.n == old(self.n)"), "Box.take", None),
    ("def f(n: int) -> int:\n    return n + 1\n", "f", None),
    ("def f(n: int) -> bool:\n    if SPEC:\n        ensures(lambda r: r or n < 5)\n    return n >= 5\n\n"
     "def g(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: f(r))\n    return 5\n", "f", None),
], ids=["a result", "a determined result", "an argument", "a determined argument", "after an exception", "kept after an exception",
        "no contract", "a word of another contract"])
def test_other_outcomes(text: str, name: str, found: str | None) -> None:
    assert loose(text, name) == found


def test_a_clause_that_is_not_defined_for_another_result() -> None:
    text = "def f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: 12 // r == 6 and r > 0)\n    return 2\n"
    assert loose(text) is None
