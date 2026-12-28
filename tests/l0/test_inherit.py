"""Classes with a base: the rewritten program does what CPython does with the original, and what is rejected."""
from __future__ import annotations

import ast
import itertools
import sys
import types
from pathlib import Path
from typing import Any

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.surface.blocks import parse
from sibon.tool.surface.subset import check_source

HEADER = "# sibon: 2027\nfrom __future__ import annotations\n"
PROOFS = Path(__file__).parents[2] / "conformance/proofs/inheritance.py"

MORE = HEADER + """
from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from typing import Self

@dataclass(slots=True)
class A:
    n: int
    log: list[str] = field(default_factory=list)

    def name(self) -> str:
        return "A"

    def shown(self) -> str:
        return self.name() + str(self.n)

    @classmethod
    def make(cls, n: int) -> Self:
        return cls(n)

    @staticmethod
    def first() -> A:
        return A(1)

    def __len__(self) -> int:
        return len(self.name())

    def __add__(self, k: int) -> A:
        return A(self.n + k)

@dataclass(slots=True)
class B(A):
    extra: int = 7

    def name(self) -> str:
        return "B" * self.extra

class C(B):
    def shown(self) -> str:
        return "C"

def both(x: A, y: A) -> str:
    return f"{x == y} {x.shown()} {len(y)} {(x + 1).shown()} {isinstance(x, B)} {isinstance(y, A)}"

def matched(x: A) -> str:
    match x:
        case C(n):
            return f"C{n}"
        case B(n, _, extra) if extra > 7:
            return f"B{n}{extra}"
        case A(n=1):
            return "one"
        case A() as same:
            return same.shown()

def changed(x: A) -> str:
    x.n += 1
    x.log.append("changed")
    return str(x.n) + str(len(x.log))

def made() -> str:
    return A.make(3).shown() + B.make(3).shown() + C.make(3).shown() + C.first().shown()
"""


def run(tree: ast.Module) -> dict[str, Any]:
    module = sys.modules["program"] = types.ModuleType("program")             # `dataclass` looks for it
    exec(compile(tree, "program", "exec"), module.__dict__)
    return module.__dict__


OBJECTS = ["A(1)", "A(2)", "B(1)", "B(1, [], 8)", "C(1)", "C(2, ['x'], 9)", "B.make(4)"]
SHAPES = ["Square(0)", "Square(3)", "Dot()"]
ACCOUNTS = ["Account('a')", "Account('a', 500)", "Savings('b', 200, rate=3)", "Joint('b', 200, 3)", "Joint.fresh('c')"]


@pytest.mark.parametrize(("text", "calls"), [
    (MORE, ["made()", *(f"both({x}, {y})" for x, y in itertools.product(OBJECTS, OBJECTS)),
            *(f"{f}({x})" for f in ("matched", "changed") for x in OBJECTS)]),
    (PROOFS.read_text(), [f"total([{', '.join(SHAPES)}])", "opened()", "Shape.unit()", "Square.unit()", *(f"side({s})" for s in SHAPES),
                          *(f"{s}.label() + str({s}.fits(5))" for s in SHAPES), *(f"name({a})" for a in ACCOUNTS), f"kinds([{', '.join(ACCOUNTS)}])",
                          *(f"[a := {a}, b := {b}, move(a, b, 60), a, b]" for a in ACCOUNTS for b in ACCOUNTS[2:])]),
])
def test_the_rewritten_program_does_the_same(text: str, calls: list[str]) -> None:
    src = SourceFile("program.py", text)
    assert [d.render() for d in check_source(src)] == []
    original, rewritten = run(ast.parse(text)), run(ast.fix_missing_locations(parse(src)))
    for call in calls:
        assert repr(eval(call, original)) == repr(eval(call, rewritten)), call


BASE = "@dataclass(slots=True)\nclass A:\n    n: int\n    def f(self) -> int:\n        return 1\n"
REJECTED = [
    ("redeclared field", BASE + "@dataclass(slots=True)\nclass B(A):\n    n: int\n"),
    ("field instead of a method", BASE + "@dataclass(slots=True)\nclass B(A):\n    f: int\n"),
    ("method instead of a field", BASE + "class B(A):\n    def n(self) -> int:\n        return 1\n"),
    ("another kind of method", BASE + "class B(A):\n    @property\n    def f(self) -> int:\n        return 1\n"),
    ("frozen and mutable", BASE + "@dataclass(frozen=True, slots=True)\nclass B(A):\n    m: int\n"),
    ("fields without a data class", BASE + "class B(A):\n    m: int\n"),
    ("two bases", BASE + "class B:\n    pass\nclass C(A, B):\n    pass\n"),
    ("base that follows", "class B(A):\n    pass\n" + BASE),
    ("generic base", "@dataclass(slots=True)\nclass A[T]:\n    n: T\nclass B(A):\n    pass\n"),
    ("objects without equality", "class A(ABC):\n    @abstractmethod\n    def f(self) -> int: ...\nclass B(A):\n    def f(self) -> int:\n        return 1\n"),
    ("abstract method without ABC", "@dataclass(slots=True)\nclass A:\n    @abstractmethod\n    def f(self) -> int: ...\n"),
    ("other parameters than the contract", "class A(ABC):\n    @abstractmethod\n    def f(self, a: int) -> int:\n        if SPEC:\n            requires(a > 0)\n"
     "@dataclass(slots=True)\nclass B(A):\n    def f(self, b: int) -> int:\n        return b\n"),
    ("overridden invariant", BASE.replace("    def f", "    @invariant\n    def ok(self) -> bool:\n        return True\n    def f")
     + "class B(A):\n    @invariant\n    def ok(self) -> bool:\n        return self.n > 0\n"),
    ("comparison that the subclass answers", BASE + "    def __lt__(self, other: A) -> bool:\n        return True\n"
     "class B(A):\n    def __gt__(self, other: A) -> bool:\n        return False\n"),
    ("test for the class of the method", BASE + "    @classmethod\n    def mine(cls, x: A) -> bool:\n        return isinstance(x, cls)\nclass B(A):\n    pass\n"),
    ("pattern for the class of the method", BASE + "    @classmethod\n    def mine(cls, x: A) -> bool:\n        match x:\n            case cls():\n"
     "                return True\n            case _:\n                return False\nclass B(A):\n    pass\n"),
    ("parameter with the name of a class", BASE + "class B(A):\n    pass\ndef f(x: A, B: int) -> bool:\n    return isinstance(x, A)\n"),
    ("type parameter with the name of a class", BASE + "class B(A):\n    pass\ndef f[B](x: A, y: B) -> B:\n    return y\n"),
    ("default of an abstract method", "class A(ABC):\n    @abstractmethod\n    def f(self, n: int = 1 // 0) -> int: ...\n"),
    ("abstract above static", "class A(ABC):\n    @abstractmethod\n    @staticmethod\n    def f() -> int: ...\n"),
    ("other parameters than the contract of the base's base", BASE.replace("return 1", "if SPEC:\n            requires(True)\n        return 1").replace("self)", "self, a: int)")
     + "class B(A):\n    def f(self, a: int) -> int:\n        return 1\nclass C(B):\n    def f(self, b: int) -> int:\n        return 1\n"),
    ("super", BASE + "class B(A):\n    def f(self) -> int:\n        return super().f()\n"),
]


@pytest.mark.parametrize("text", [t for _, t in REJECTED], ids=[n for n, _ in REJECTED])
def test_rejected(text: str) -> None:
    imports = "from abc import ABC, abstractmethod\nfrom dataclasses import dataclass\nfrom sibon import SPEC, invariant, requires\n"
    assert "D304" in {d.code for d in check_source(SourceFile("program.py", HEADER + imports + text))}
