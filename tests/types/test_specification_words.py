"""Where the words of specifications can be used, and names for expressions in clauses."""
from __future__ import annotations

import pytest

from adder.tool.source import SourceFile
from adder.tool.stages import check, prove

HEADER = """\
# adder: 2027
from dataclasses import dataclass

from adder import SPEC, Mut, done, ensures, ghost, implies, invariant, old, requires


@ghost
def small(n: int) -> bool:
    return implies(n > 0, n < 10)


@dataclass(slots=True)
class Box:
    n: int

    @invariant
    def sound(self) -> bool:
        return small(self.n)


"""


def source(text: str) -> SourceFile:
    return SourceFile("program.py", HEADER + text)


@pytest.mark.parametrize("body", ["return b.sound()", "return any(map_(b) for map_ in (1,))", "return use(b.sound)"])
def test_executable_code_cannot_use_an_invariant(body: str) -> None:
    src = source("def use(p: bool) -> bool:\n    return p\n\n\ndef f(b: Box) -> bool:\n    " + body + "\n")
    assert check(src) != []


def test_a_specification_can() -> None:
    src = source("def f(b: Box) -> int:\n    if SPEC:\n        ensures(b.sound())\n    return b.n\n")
    assert check(src) == [] and {r.verdict for r in prove(src)} == {"proved"}


def verdict(contract: str, body: str) -> str:
    src = source(f"def f(xs: Mut[list[int]], k: int) -> int:\n    if SPEC:\n{contract}\n    {body}\n")
    assert check(src) == []
    return next(r.verdict for r in prove(src, ["f"]))


@pytest.mark.parametrize("contract, expected", [
    ("        n = len(xs)\n        ensures(n == old(n) + 1)", "proved"),            # in the state of the clause
    ("        n = len(xs)\n        ensures(n == old(n))", "refuted"),
    ("        ensures(len(xs) > 0)\n        n = len(xs)\n        m = n + k\n        ensures(m - k == n)", "proved"),
    ("        first = xs[0]\n        ensures(first == k)", "refuted"),                 # undefined for an empty list, and not k
    ("        n = len(xs)\n        requires(n == 0)\n        ensures(xs == [k])\n        assert n == 0", "proved"),
])
def test_a_name_stands_for_its_expression(contract: str, expected: str) -> None:
    assert verdict(contract, "xs.append(k)\n    return 0") == expected


def test_a_name_can_stand_for_a_comprehension_with_the_same_variable() -> None:
    src = source("def f(xs: list[int]) -> int:\n    if SPEC:\n        squares = [k * k for k in xs]\n"
                 "        ensures(lambda k: k == len([squares for k in xs]))\n    return len(xs)\n")
    assert check(src) == [] and {r.verdict for r in prove(src, ["f"])} == {"proved"}


def test_done_names_the_right_expression() -> None:
    src = source("def f(xs: list[int]) -> int:\n    n = 0\n    for _ in range(len(xs)):\n        if SPEC:\n"
                 "            invariant(n == len(done(xs)))\n        n += 1\n    return n\n")
    (diag,) = check(src)
    assert diag.code == "S424" and "so here it is `done(range(len(xs)))`" in diag.message


def test_the_first_source_of_a_comprehension_is_outside_of_it() -> None:
    src = source("def f(xs: list[int], x: int) -> list[int]:\n    if SPEC:\n        near = [y for y in xs if y > x]\n"
                 "        ensures(lambda r: r == near and all(x == x for x in near))\n    return [y for y in xs if y > x]\n")
    assert check(src) == [] and {r.verdict for r in prove(src, ["f"])} == {"proved"}
    inner = source("def f(xs: list[int], x: int) -> int:\n    if SPEC:\n        near = [y for y in xs if y > x]\n"
                   "        ensures(all(y in near for x in xs for y in near))\n    return 0\n")
    assert {d.code for d in check(inner)} == {"S140"}
