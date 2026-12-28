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
    ("A.__init__", "refuted", "class A:\n    def __init__(self, n: int) -> None:\n        if n < 0:\n            raise ValueError('n')\n        self.n = n"),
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
