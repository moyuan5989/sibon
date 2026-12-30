"""Classes with an `__init__`. The correct programs are in `conformance/proofs/constructors.py`."""
from __future__ import annotations

import runpy
from pathlib import Path
from typing import Any

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

PROOFS = Path(__file__).resolve().parents[2] / "conformance/proofs/constructors.py"
HEADER = """\
# sibon: 2027
from __future__ import annotations
from dataclasses import dataclass, field, replace

from sibon import SPEC, Mut, Own, clone, ensures, invariant, mutating, old, raises, requires


class Box:
    def __init__(self, n: int, xs: Own[list[int]]) -> None:
        if SPEC:
            requires(n > 0)
            ensures(self.n == n and self.xs == old(xs))
        self.n = n
        self.xs = xs


@dataclass
class Shelf:
    box: Box


"""


def source(text: str) -> SourceFile:
    return SourceFile("program.py", HEADER + text + "\n")


@pytest.mark.parametrize("code, text", [
    ("S129", "class A:\n    def __init__(self) -> None:\n        self.xs: list[int] = []\n        return self.xs.append(1)"),
    ("S129", "class A:\n    def __init__(self) -> None:\n        self.n = 1\n        try:\n            return\n        finally:\n            self.n = 2"),
    ("S129", "class A:\n    def __init__(self, B: int, A: int) -> None:\n        self.n = A"),
    ("S402", "class A:\n    def __init__(self, c: bool) -> None:\n        if c:\n            self.x = 1"),
    ("S402", "class A:\n    def __init__(self) -> None:\n        self.x: int = self.y\n        self.y = 1"),
    ("S410", "class A:\n    def __init__(self, n: int) -> None:\n        self.x = n\n        self.x = 'a'"),
    ("S410", "def f(b: Box) -> Box:\n    return replace(b, n=2)"),
    ("S411", "def f(a: Box, b: Box) -> bool:\n    return a == b"),
    ("S411", "def f(a: list[Box], b: list[Box]) -> bool:\n    return a != b"),
    ("S411", "def f(a: list[Box]) -> bool:\n    return a == [Box(1, [])]"),
    ("S411", "def f(a: Shelf, b: Shelf) -> bool:\n    return a == b"),
    ("S411", "def f(a: Shelf, b: list[Shelf]) -> bool:\n    return a in b"),
    ("S411", "def f(a: Shelf, b: list[Shelf]) -> int:\n    return b.count(a)"),
    ("S411", "def f(a: Mut[Box]) -> None:\n    if SPEC:\n        ensures(a == old(a))"),
    ("S415", "def f(b: Box) -> int:\n    match b:\n        case Box(n, _):\n            return n"),
    ("S415", "def f() -> Box:\n    return Box(1)"),
    ("S407", "def f(d: dict[Box, int]) -> int:\n    return 0"),
    ("S407", "@dataclass(frozen=True)\nclass A:\n    b: Box"),
    ("S504", "class A:\n    def __init__(self, xs: list[int]) -> None:\n        self.xs = xs"),
    ("S501", "class A:\n    def __init__(self, xs: Own[list[int]]) -> None:\n        self.a = xs\n        self.b = xs"),
    ("D304", "class A(Box):\n    pass"),
])
def test_reject(code: str, text: str) -> None:
    assert code in {d.code for d in check(source(text))}


@pytest.mark.parametrize("name, verdict, text", [
    ("f", "refuted", "def f() -> Box:\n    return Box(0, [])"),
    ("A.__init__", "refuted", "class A:\n    def __init__(self, n: int) -> None:\n        if SPEC:\n            ensures(self.n == n)\n        self.n: int = n + 1"),
    ("A.__init__", "refuted", "class A:\n    def __init__(self, n: int) -> None:\n        self.n = n\n\n    @invariant\n"
                              "    def positive(self) -> bool:\n        return self.n > 0"),
    ("A.__init__", "refuted", "class A:\n    def __init__(self, n: int) -> None:\n        if n < 0:\n            raise ValueError('n')\n        self.n: int = 1 // n"),
    ("f", "unproved", "class A:\n    def __init__(self) -> None:\n        if SPEC:\n            raises(ValueError, True)\n        raise ValueError('no')\n\n\n"
                     "@dataclass\nclass B:\n    a: A = field(default_factory=A)\n\n\ndef f() -> B:\n    return B()"),
    ("f", "refuted", "def f() -> int:\n    if SPEC:\n        ensures(lambda r: r == 1)\n    a = Box(1, [])\n    b = clone(a)\n    b.n = 2\n    return b.n"),
])
def test_verdict(name: str, verdict: str, text: str) -> None:
    src = source(text)
    assert check(src) == []
    assert {r.function: r.verdict for r in prove(src)}[name] == verdict


def test_the_class_stays_as_it_is_in_python() -> None:
    module: dict[str, Any] = runpy.run_path(str(PROOFS))
    span, node = module["Span"](5, 2), module["Node"](1, [2])
    assert (span.lo, span.hi, span.width) == (2, 5, 3)
    assert vars(node) == {"value": 1, "rest": [2, 1], "next": None}
    assert module["Span"](1, 2) != module["Span"](1, 2)
    assert (module["deposit"](), module["nodes"](), module["held"](), module["many"](4)) == (5, 7, 3, 4)
    with pytest.raises(ValueError, match="negative balance"):
        module["Account"]("ann", -1)


@pytest.mark.parametrize("block", [
    "match n:\n            case 0:\n                pass\n            case self:\n                self.n = 1",
    "try:\n            pass\n        except ValueError as self:\n            self.n = 1",
])
def test_the_new_object_keeps_its_name(block: str) -> None:
    text = f"class A:\n    def __init__(self, n: int) -> None:\n        self.n = n\n        {block}"
    assert "S129" in [d.code for d in check(source(text))]


@pytest.mark.parametrize("body", [
    "if SPEC:\n        requires(n > 0)\n        ensures(lambda Box: Box == n)\n    return Box(n, []).n",
    "if SPEC:\n        requires(n > 0)\n    ns = [Box for Box in range(n)]\n    return Box(n, []).n + len(ns) - n",
    "if SPEC:\n        requires(n > 0)\n    return n + sum(Box * 0 for Box in Box(n, []).xs)",
])
def test_a_variable_hides_the_class_only_where_it_is_known(body: str) -> None:
    src = source(f"def f(n: int) -> int:\n    {body}")
    assert check(src) == []
    assert {r.function: r.verdict for r in prove(src)}["f"] == "proved"


def test_an_init_can_end_in_branches_that_all_return() -> None:
    text = """\
class A:
    def __init__(self, b: bool) -> None:
        if SPEC:
            ensures(self.n == (1 if b else 2))
        match b:
            case True:
                self.n = 1
                return
            case False:
                self.n = 2
                return


def called(Box: Callable[[int], int]) -> int:
    if SPEC:
        ensures(lambda r: r == Box(1))
    return Box(1)
"""
    program = SourceFile("program.py", HEADER.replace("from dataclasses", "from collections.abc import Callable\nfrom dataclasses") + text)
    assert check(program) == []
    assert [r for r in prove(program) if r.open] == []
