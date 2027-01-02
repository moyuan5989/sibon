"""Syntax-level L0: one rejection test per rule, plus programs that must be accepted.

Each case is a whole module body; the edition line is added by the helper.
"""
from __future__ import annotations

import sys
import textwrap
from pathlib import Path

import pytest

from sibon.tool.rules import RULES
from sibon.tool.source import SourceFile
from sibon.tool.stages import check
from sibon.tool.surface.subset import check_source

ROOT = Path(__file__).resolve().parents[2]


def codes(body: str, edition: str = "2027") -> list[str]:
    text = f"# sibon: {edition}\n" + textwrap.dedent(body).lstrip("\n")
    return [d.code for d in check_source(SourceFile("t.py", text))]


REJECT: list[tuple[str, str, str]] = [
    ("X001", "def f(:\n    pass\n", "syntax error"),
    ("X001", "def f() -> int:\n    break\n    return 1\n", "break outside a loop"),
    ("X001", "def f(a: int, a: int) -> int:\n    return a\n", "duplicate parameter"),
    ("S101", "x = 1\nprint_me = [1, [2]]\n", "a list in a list of the module"),
    ("S101", "d = {'a': 1}\ne = {**d}\n", "unpacking in a dictionary of the module"),
    ("S101", "s = {1, 2}\n", "a set of the module"),
    ("S101", "if True:\n    pass\n", "top-level statement"),
    ("S102", "import os\n", "stdlib module"),
    ("S102", "from asyncio import gather\n", "asyncio"),
    ("S102", "from sibon.magic import x\n", "unknown sibon module"),
    ("S103", "from typing import *\n", "star import"),
    ("S103", "def f() -> None:\n    from typing import Protocol\n", "import in a function"),
    ("S104", "from typing import Any\n", "Any"),
    ("S104", "from sibon import requires as req\n", "alias of sibon vocabulary"),
    ("S104", "from sibon import nothing_here\n", "not exported"),
    ("S104", "import sibon\n", "plain import of sibon"),
    ("S104", "from __future__ import annotations as SPEC\n", "a future import with another name"),
    ("S104", "from dataclasses import clone\n", "no such name in the module"),
    ("S105", "def f(x: int) -> int:\n    return hash(x)\n", "hash"),
    ("S105", "def f(x: int) -> bool:\n    return type(x) == int\n", "type()"),
    ("S105", "def f(o: int) -> int:\n    return getattr(o, 'real')\n", "getattr"),
    ("S106", "def f(x: int) -> int:\n    return x.__abs__()\n", "dunder attribute"),
    ("S106", "def __len__(x: int) -> int:\n    return x\n", "special method outside a class"),
    ("S106", "@dataclass(slots=True)\nclass A:\n    n: int\n    def __eq__(self, other: A) -> bool:\n        return True\n", "own equality"),
    ("S107", "def f(x: int) -> None:\n    print(x)\n", "print"),
    ("S107", "def f(p: str) -> None:\n    open(p)\n", "open"),
    ("S108", "from sibon import SPEC\ndef f(x: int) -> int:\n    if not SPEC:\n        pass\n    return x\n", "not SPEC"),
    ("S108", "from sibon import SPEC, requires\ndef f(x: int) -> int:\n    if SPEC:\n        requires(x > 0)\n"
             "    else:\n        pass\n    return x\n", "else"),
    ("S109", "def f(list: int) -> int:\n    return list\n", "parameter shadows builtin"),
    ("S109", "def done(x: int) -> int:\n    return x\n", "function named like a word of specifications"),
    ("S109", "from collections.abc import Callable\ndef f(old: Callable[[int], int]) -> int:\n    return 1\n", "so is a function value"),
    ("S110", "def f() -> None:\n    global g\n", "global"),
    ("S110", "def f(x: int) -> None:\n    del x\n", "del"),
    ("S111", "def f(a: int, b: int) -> bool:\n    return a is b\n", "is"),
    ("S112", "def f() -> int:\n    g = lambda x: x\n    return g(1)\n", "stored lambda"),
    ("S113", "def f(acc: list[int] = []) -> int:\n    return len(acc)\n", "mutable default"),
    ("S113", "def f(t: tuple[list[int], int] = ([], 0)) -> int:\n    return t[1]\n", "mutable default inside a tuple"),
    ("S113", "def f(xs: list[int] = sorted((2, 1))) -> int:\n    return len(xs)\n", "default computed by a call"),
    ("S139", "from sibon import Mut\ndef f(xs: Mut[list[int]]) -> None:\n    a, xs = 1, [2]\n", "Mut parameter in a tuple target"),
    ("S114", "def f(n: int) -> list[list[int]]:\n    return [[0] * n] * 2\n", "shared rows"),
    ("S115", "def f(xs: list[int]) -> int:\n    e = enumerate(xs)\n    return 0\n", "stored enumerate"),
    ("S116", "def f(xs: list[int], d: int) -> int:\n    return max((x for x in xs), default=1 // d)\n", "argument beside a genexp"),
    ("S139", "from sibon import Mut\ndef f(xs: Mut[list[int]]) -> None:\n    for xs in range(3):\n        pass\n", "loop rebinds Mut"),
    ("S139", "from sibon import Mut\ndef f(xs: Mut[list[int]], n: int) -> None:\n    match n:\n        case int(xs):\n            pass\n",
     "capture rebinds Mut"),
    ("S116", "def f(xs: list[int]) -> int:\n    g = (x for x in xs)\n    return 0\n", "stored genexp"),
    ("S117", "def f(x: int) -> int:\n    try:\n        return 1 // x\n    except Exception:\n        return 0\n", "broad"),
    ("S117", "def f(x: int) -> int:\n    try:\n        return 1 // x\n    except:\n        return 0\n", "bare"),
    ("S117", "def f(x: int) -> int:\n    try:\n        return 1 // x\n    except RecursionError:\n        return 0\n", "abort"),
    ("S117", "def f(s: str, n: int) -> int:\n    try:\n        return len(s * n)\n    except OverflowError:\n"
             "        return -1\n", "overflow"),
    ("S117", "def f() -> int:\n    try:\n        return f()\n    except RuntimeError:\n        return -1\n", "recursion"),
    ("S117", "def f() -> int:\n    try:\n        return 1\n    except AssertionError:\n        return -1\n", "assertion"),
    ("S118", "def f() -> int:\n    raise StopIteration\n", "StopIteration"),
    ("S118", "def f() -> int:\n    raise OverflowError\n", "OverflowError"),
    ("S118", "def f() -> int:\n    raise AssertionError('x', 1)\n", "AssertionError"),
    ("S104", "from typing import NamedTuple\n", "use a class with `@dataclass(frozen=True)`"),
    ("S118", "def f() -> int:\n    raise MemoryError('x')\n", "MemoryError"),
    ("S119", "def f(x: int) -> int:\n    try:\n        return 1 // x\n    except* ValueError:\n        return 0\n", "except*"),
    ("S120", "def f(x: int) -> int:\n    try:\n        return 1 // x\n    finally:\n        return 2\n", "return in finally"),
    ("S120", "def f(x: int) -> int:\n    try:\n        return 1 // x\n    finally:\n        raise ValueError\n", "raise in finally"),
    ("S121", "def f() -> None:\n    raise\n", "bare raise"),
    ("S122", "def f(x: int) -> str:\n    return '%d' % x\n", "percent"),
    ("S122", "def f(x: int) -> str:\n    return '{}'.format(x)\n", "format"),
    ("S122", "def f(x: int) -> str:\n    return f'{x!r}'\n", "conversion"),
    ("S122", "def f(x: int) -> str:\n    return f'{x:>5f}'\n", "format spec"),
    ("S122", "def f(x: int) -> str:\n    return repr(x)\n", "repr"),
    ("S123", "from sibon import requires\ndef f(x: int) -> int:\n    requires(x > 0)\n    return x\n", "clause outside block"),
    ("S123", "from sibon import SPEC, invariant\ndef f(x: int) -> int:\n    if SPEC:\n        invariant(x > 0)\n"
             "    return x\n", "invariant in contract"),
    ("S123", "from sibon import SPEC, requires\ndef f(x: int) -> int:\n    if SPEC:\n        assert x == x\n        requires(x > 0)\n"
             "    return x\n", "clause after a proof step"),
    ("S123", "from sibon import SPEC, invariant\ndef f(x: int) -> int:\n    for _ in range(x):\n        if SPEC:\n"
             "            invariant(True)\n            assert x == x\n            invariant(x > 0)\n    return x\n", "clauses around a proof step"),
    ("S124", "from sibon import SPEC, ensures\ndef f(x: int) -> int:\n    y = x\n    for _ in range(x):\n        if SPEC:\n"
             "            assert True\n            y = 0\n    return y\n", "assignment to an executable variable at the start of a loop"),
    ("S123", "from sibon import SPEC, ensures, trusted\n@trusted\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(True)\n"
             "        assert x == x\n    return x\n", "proof steps in a trusted function"),
    ("S123", "from sibon import SPEC, ensures, trusted\n@trusted\ndef f(x: int) -> int:\n    import json\n    if SPEC:\n"
     "        ensures(True)\n    return x\n", "contract of a trusted function after another statement"),
    ("S107", "from sibon import SPEC, ensures, trusted\n@trusted\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(print(x))\n"
     "    return x\n", "contract of a trusted function is checked"),
    ("S123", "from sibon import old\ndef f(x: int) -> int:\n    return old(x)\n", "old outside spec"),
    ("S124", "from sibon import SPEC, ensures\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(x >= 0)\n"
             "    y = x\n    if SPEC:\n        y = 0\n    return y\n", "proof block assigns executable variable"),
    ("S124", "from sibon import SPEC, ensures\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(x >= 0)\n"
             "    if SPEC:\n        return 0\n    return x\n", "return in proof block"),
    ("S125", "from sibon import SPEC, ensures\ndef helper(x: int) -> int:\n    return x\n"
             "def f(x: int) -> int:\n    if SPEC:\n        ensures(x >= 0)\n    if SPEC:\n        helper = 1\n"
             "    return x\n", "ghost shadows global (A9)"),
    ("S126", "def f(xs: list[int]) -> int:\n    for x in xs:\n        pass\n    return x\n", "loop variable after loop"),
    ("S126", "def f(x: int) -> int:\n    try:\n        return 1 // x\n    except ZeroDivisionError as e:\n"
             "        pass\n    return e\n", "except name after its block"),
    ("S127", "from enum import Enum\nclass Color(Enum):\n    RED = 1\n    BLUE = 2\nRED = Color.RED\n"
             "def f(c: Color) -> int:\n    match c:\n        case RED:\n            return 1\n", "capture pattern"),
    ("S128", "def f(x: bytearray) -> int:\n    return 0\n", "bytearray"),
    ("S129", "class Plain:\n    x: int\n", "class without __init__"),
    ("S129", "class P:\n    n = 0\n    def __init__(self) -> None:\n        self.x = 1\n", "class attribute next to __init__"),
    ("S129", "class P:\n    def __init__(self, a) -> None:\n        self.x = a\n", "field of an unknown type"),
    ("S129", "class P:\n    def __init__(self, a: int) -> int:\n        self.x = a\n", "result of __init__"),
    ("S129", "class P:\n    def __init__(self, a: int) -> None:\n        self.x = a\n        self.f()\n    def f(self) -> None:\n        pass\n",
     "method of an incomplete object"),
    ("S129", "class P:\n    def __init__(self, a: int) -> None:\n        self.x = a\n        keep(self)\n\ndef keep(p: P) -> None:\n    pass\n",
     "incomplete object as an argument"),
    ("S129", "class P:\n    def __init__(self, ps: list[P]) -> None:\n        self.n: int = 1\n        qs = sorted(ps, key=lambda self: self.n)\n",
     "another self"),
    ("S129", "class P:\n    def __init__(self) -> None:\n        self.f = 1\n    def f(self) -> int:\n        return 1\n", "field and method"),
    ("S129", "class P[T]:\n    def __init__(self, a: T) -> None:\n        self.x = a\n", "generic class with __init__"),
    ("S129", "from sibon import SPEC, ensures, old\nclass P:\n    def __init__(self, a: int) -> None:\n        if SPEC:\n"
             "            ensures(old(self.x) == a)\n        self.x = a\n", "old object of a constructor"),
    ("S106", "from dataclasses import dataclass\n@dataclass\nclass P:\n    x: int\n    def __init__(self) -> None:\n        self.x = 1\n",
     "__init__ of a data class"),
    ("S129", "from dataclasses import dataclass\n@dataclass(slots=True)\nclass P:\n    count = 0\n", "class attribute"),
    ("S129", "from dataclasses import dataclass\n@dataclass(frozen=True)\nclass E(Exception):\n    code: int\n",
             "frozen exception"),
    ("S129", "from dataclasses import dataclass, field\n@dataclass(frozen=True, slots=True, eq=False)\nclass A:\n    x: int\n", "record eq option"),
    ("S129", "from dataclasses import dataclass\n@dataclass(frozen=not 0, slots=True)\nclass A:\n    x: int\n", "computed option"),
    ("S129", "from dataclasses import dataclass, field\n@dataclass(frozen=True, slots=True)\nclass A:\n    x: int = field(compare=False)\n", "field compare"),
    ("S129", "from dataclasses import dataclass, field\n@dataclass\nclass E(Exception):\n    x: int\n", "exception with generated eq"),
    ("S104", "from typing import ClassVar\n", "ClassVar"),
    ("S130", "async def a() -> int:\n    return 1\nasync def f() -> int:\n    x = await a() + await a()\n"
             "    return x\n", "await in expression"),
    ("S130", "async def a() -> int:\n    return 1\nasync def f() -> list[int]:\n    return [await a() for _ in range(2)]\n",
             "await in comprehension"),
    ("S131", "async def a(xs: list[int]) -> int:\n    return 1\nasync def f(xs: list[int]) -> int:\n    c = a(xs)\n"
             "    return await c\n", "stored coroutine"),
    ("S132", "import asyncio\nasync def a() -> int:\n    return 1\nasync def f() -> None:\n"
             "    await asyncio.gather(a(), a())\n", "asyncio.gather"),
    ("S133", "from sibon.aio import gather\nasync def a() -> int:\n    return 1\nasync def f() -> None:\n"
             "    await gather(a())\n", "gather arity"),
    ("S133", "from sibon.aio import gather_all\nasync def a(x: int) -> int:\n    return x\n"
             "async def f(xs: tuple[int, ...]) -> None:\n    await gather_all((a(x) for x in xs), limit=0)\n", "limit 0"),
    ("S134", "from collections.abc import Callable\nfrom sibon.aio import gather_all\n"
             "async def a(k: Callable[[str], bool]) -> int:\n    return 1\n"
             "async def f(ls: tuple[str, ...]) -> list[int]:\n"
             "    return await gather_all((a(lambda c: c == l) for l in ls))\n", "AH2"),
    ("S403", "from enum import Enum\nclass E(Enum):\n    X = 1\n    @staticmethod\n    def _generate_next_value_(n: int) -> int:\n        return 7\n", "name with a meaning in Enum"),
    ("S403", "X = 2\nfrom enum import Enum\nclass E(Enum):\n    X = 1\n    @staticmethod\n    def f(x: int = X) -> int:\n        return x\n", "default that means a member"),
    ("S403", "from enum import Enum\nclass E(Enum):\n    X = 1\n    def property(self) -> int:\n        return 2\n    @property\n    def p(self) -> int:\n        return 1\n",
     "method with the name of a decorator"),
    ("S138", "from enum import Enum\n@property\nclass E(Enum):\n    X = 1\n", "decorator of a class"),
    ("S138", "from enum import Enum\nclass E(Enum):\n    X = 1\n    @staticmethod()\n    def f() -> int:\n        return 1\n", "decorator with parentheses"),
    ("S138", "import functools\n@functools.cache\ndef f(x: int) -> int:\n    return x\n", "decorator"),
    ("S139", "from sibon import Mut\ndef f(xs: Mut[list[int]]) -> None:\n    xs = []\n", "Mut rebinding"),
    ("C201", "def f(x: int | None) -> bool:\n    return x == None\n", "== None"),
    ("C202", "def f(a: list[int], b: list[int]) -> int:\n    return sum(x for x, y in zip(a, b))\n", "zip"),
    ("C203", "def f(xs: list[int]) -> int:\n    for x in xs:\n        pass\n    else:\n        return 1\n    return 0\n",
             "for else"),
    ("C204", "def f() -> int:\n    a = b = 1\n    return a + b\n", "chained assignment"),
    ("S140", "from sibon import SPEC, ensures\ndef f(k: int) -> int:\n    if SPEC:\n        a = 1\n        ensures(k == k)\n    return 0\n",
     "definition without a use"),
    ("S140", "from sibon import SPEC, ensures\ndef f(k: int) -> int:\n    if SPEC:\n        x = k\n        ensures(x == k)\n    x = 1\n    return x\n",
     "definition with the name of a variable"),
    ("S140", "from sibon import SPEC, ensures\ndef f(k: int) -> int:\n    if SPEC:\n        a = 1\n        a = 2\n        ensures(k == a)\n    return 0\n",
     "two definitions of a name"),
    ("S140", "from sibon import SPEC, ensures\ndef f(k: int) -> int:\n    if SPEC:\n        a = k + 1\n        ensures(all(a > k for k in (1, 2)))\n"
             "    return 0\n", "definition with a captured variable"),
    ("C206", "def f(a: int, b: int, c: int) -> bool:\n    return a < b > c\n", "mixed chain"),
    ("C207", "def f(xs: list[int]) -> int:\n    if (n := len(xs)) > 0:\n        return n\n    return 0\n", "walrus"),
    ("D301", "def f() -> int:\n    yield 1\n", "yield"),
    ("D302", "def f() -> int:\n    def g() -> int:\n        return 1\n    return g()\n", "nested def"),
    ("D303", "def f(xs: list[int]) -> list[int]:\n    return list(map(abs, xs))\n", "map"),
    ("D304", "class A(Exception):\n    pass\nclass B(A, KeyError):\n    pass\n", "inheritance"),
    ("D305", "def f(xs: list[int]) -> list[int]:\n    return xs[::2]\n", "step"),
    ("D306", "async def f(xs: list[int]) -> None:\n    async for x in xs:\n        pass\n", "async for"),
    ("D307", "def f(a: int, b: int) -> int:\n    return a / b\n", "true division"),
    ("D307", "def f() -> int:\n    x = 1.5\n    return 0\n", "float literal"),
    ("D308", "def f(*xs: int) -> int:\n    return 0\n", "varargs"),
    ("D308", "def f(xs: list[int]) -> int:\n    a, *b = xs\n    return a\n", "star in a target"),
    ("D308", "def f(xs: list[int]) -> int:\n    return max(*xs)\n", "star in a call"),
]


@pytest.mark.parametrize(("code", "body", "label"), REJECT, ids=[f"{c}-{label}" for c, _, label in REJECT])
def test_reject(code: str, body: str, label: str) -> None:
    assert code in codes(body), f"{label}: expected {code}"


@pytest.mark.skipif(sys.version_info < (3, 15), reason="lazy imports need Python 3.15")
def test_lazy_imports() -> None:
    assert codes("lazy from collections.abc import Sequence\n") == ["S103"]
    assert codes("lazy import typing\n") == ["S103"]


@pytest.mark.skipif(sys.version_info < (3, 15), reason="unpacking in comprehensions needs Python 3.15")
def test_dict_unpacking() -> None:
    assert "D308" in codes("def f(ds: list[dict[str, int]]) -> dict[str, int]:\n    return {**d for d in ds}\n")


def test_the_parser_uses_the_running_version() -> None:
    text = "def f[T = int](x: T) -> T:\n    return x\n"
    assert codes(text) == (["X001"] if sys.version_info < (3, 13) else [])


def test_future_imports() -> None:
    assert codes("from __future__ import annotations\n") == []
    assert codes("from __future__ import annotations, division\n") == ["S102"]
    assert codes("from __future__ import division\n") == ["S102"]
    assert codes("from typing import Annotated\nfrom __future__ import annotations\n") == ["X001"]


def test_every_syntax_rule_has_a_rejection_test() -> None:
    tested = {c for c, _, _ in REJECT} | {"X002", "X003", "S408"}
    untested = sorted(c for c, r in RULES.items() if r.stage == "syntax" and c not in tested)
    assert untested == []


def test_unknown_edition() -> None:
    assert codes("def f() -> int:\n    return 1\n", edition="2030") == ["X002"]


def test_nesting() -> None:
    def found(expression: str) -> list[str]:
        return [d.code for d in check(SourceFile("m.py", f"# sibon: 2027\ndef f(x: int) -> int:\n    return {expression}\n"))]

    assert found(" + ".join(["x"] * 2000)) == []
    assert found("-" * 100_000 + "x") == ["X003"]


def test_lines_are_those_of_python() -> None:
    source = SourceFile("m.py", "# sibon: 2027\nX = '\x0c\u2028'\r\nY = 1\n")
    assert source.lines == ["# sibon: 2027\n", "X = '\x0c\u2028'\r\n", "Y = 1\n"]


ACCEPT: list[tuple[str, str]] = [
    ("`_` bound in nested loops and by unpacking",
     "def f(n: int) -> int:\n    for _ in range(n):\n        for _ in range(2):\n            pass\n    _, k = (1, n)\n    return k\n"),
    ("contract and loop blocks",
     "from sibon import SPEC, decreases, ensures, invariant, requires\n"
     "def f(xs: tuple[int, ...]) -> int:\n    \"\"\"Doc.\"\"\"\n    if SPEC:\n        requires(len(xs) > 0)\n"
     "        ensures(lambda r: r >= 0)\n    i = 0\n    while i < len(xs):\n        if SPEC:\n"
     "            invariant(0 <= i <= len(xs))\n            decreases(len(xs) - i)\n        i += 1\n    return i\n"),
    ("proof steps after the clauses",
     "from sibon import SPEC, ensures, invariant\ndef f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == n)\n"
     "        twice = n + n\n        assert twice == 2 * n\n    for _ in range(3):\n        if SPEC:\n            invariant(n == n)\n"
     "            assert n <= n\n    return n\n"),
    ("a function and a loop that start with proof steps",
     "from sibon import SPEC\ndef f(n: int) -> int:\n    if SPEC:\n        assert n == n\n    for _ in range(3):\n"
     "        if SPEC:\n            assert n <= n\n    return n\n"),
    ("proof block with a fresh ghost variable",
     "from sibon import SPEC, ensures\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == x)\n"
     "    y = x\n    if SPEC:\n        ghost_y = y + 1\n        assert ghost_y > y\n    return y\n"),
    ("two loops may reuse a loop variable",
     "def f(xs: list[int]) -> int:\n    n = 0\n    for x in xs:\n        n += x\n    for x in xs:\n        n += x\n"
     "    return n\n"),
    ("comprehension variable does not leak",
     "def f(xs: list[int]) -> bool:\n    for x in xs:\n        pass\n    return all(x > 0 for x in xs)\n"),
    ("EAFP with a specific exception",
     "def f(d: dict[str, int], k: str) -> int:\n    try:\n        v = d[k]\n    except KeyError:\n        return 0\n    return v\n"),
    ("break inside a loop inside finally",
     "def f(xs: list[int]) -> int:\n    try:\n        n = 1\n    finally:\n        for x in xs:\n            break\n"
     "    return n\n"),
    ("is None",
     "def f(x: int | None) -> bool:\n    return x is None or x is not None\n"),
    ("chains in one direction",
     "def f(a: int, b: int, c: int) -> bool:\n    return 0 <= a < b <= c\n"),
    ("structured async",
     "from sibon.aio import gather, gather_all\nasync def a(x: int) -> int:\n    return x\n"
     "async def f(xs: tuple[int, ...]) -> int:\n    n, m = await gather(a(1), a(2))\n"
     "    ys = await gather_all((a(x) for x in xs), limit=4)\n    return n + m + sum(ys)\n"),
    ("Protocol stub raises NotImplementedError",
     "from typing import Protocol\nfrom sibon import Capability\nclass Http(Capability, Protocol):\n"
     "    def get(self, url: str) -> str:\n        raise NotImplementedError\n"),
    ("enum and match",
     "from enum import Enum\nclass Color(Enum):\n    RED = 1\n    BLUE = 2\n"
     "def f(c: Color) -> int:\n    match c:\n        case Color.RED:\n            return 1\n        case Color.BLUE:\n"
     "            return 2\n"),
    ("views used directly",
     "def f(d: dict[str, int]) -> int:\n    n = 0\n    for k, v in d.items():\n        n += v\n"
     "    return n + sum(d.values()) + len(list(enumerate(d.keys())))\n"),
    ("trusted body is not checked",
     "from sibon import trusted\n@trusted\ndef parse(text: str) -> int:\n    import json\n    print(text)\n"
     "    return int(json.loads(text))\n"),
    ("lambda as keyword argument",
     "def f(xs: list[str]) -> list[str]:\n    return sorted(xs, key=lambda s: len(s))\n"),
    ("str.join of a generator",
     "def f(xs: list[str]) -> str:\n    return ','.join(x for x in xs)\n"),
    ("exception with a field and a field factory",
     "from dataclasses import dataclass, field\n@dataclass(eq=False)\nclass E(Exception):\n    x: int\n"
     "@dataclass(slots=True)\nclass A:\n    xs: list[int] = field(default_factory=list)\n"),
    ("module constants",
     "LIMIT = 10\nNAMES = frozenset({'a', 'b'})\nPAIR: tuple[int, int] = (1, -2)\n"),
]


@pytest.mark.parametrize(("label", "body"), ACCEPT, ids=[label for label, _ in ACCEPT])
def test_accept(label: str, body: str) -> None:
    assert codes(body) == []


def test_examples_are_accepted() -> None:
    for path in sorted((ROOT / "examples").glob("*.py")):
        src = SourceFile(str(path), path.read_text(encoding="utf-8"))
        assert [d.render() for d in check_source(src)] == [], path.name


def test_span_columns_are_characters() -> None:
    text = "# sibon: 2027\ndef f(x: int) -> str:\n    s = 'é'; return f'{x!r}'\n"
    (diag,) = check_source(SourceFile("t.py", text))
    assert (diag.code, diag.span.line, diag.span.col) == ("S122", 3, 23)


REACHED = """\
def some(xs: list[int], c: bool) -> int:
    for i in xs:
        pass
    if c:
        i = 1
    return i


def round_again(xs: list[int], n: int) -> int:
    i = 0
    for _ in range(n):
        n += i
        for i in xs:
            pass
    return n


def handled(x: int) -> int:
    e = 1
    try:
        x = 1 // x
    except ZeroDivisionError as e:
        pass
    return e


def other_part(x: int, xs: list[int]) -> int:
    i = 1
    try:
        for i in xs:
            x = x // i
    except ZeroDivisionError:
        x = i
    return x


def added(xs: list[int]) -> int:
    for i in xs:
        pass
    i += 1
    return 0


def tested(xs: list[int]) -> int:
    i = 5
    while i > 0:
        for i in xs:
            pass
    return 0


def unpacked(rows: list[tuple[int, int]]) -> int:
    for a, b in rows:
        pass
    a = 1
    return a + b
"""


def test_a_value_from_a_block_can_still_be_there() -> None:
    """A later or another assignment, or one that is not on every path, does not help."""
    found = check_source(SourceFile("t.py", "# sibon: 2027\n" + REACHED))
    names = [line.removeprefix("def ").partition("(")[0] for line in REACHED.split("\n") if line.startswith("def ")]
    starts = [i for i, line in enumerate(REACHED.split("\n"), 2) if line.startswith("def ")]
    assert {d.code for d in found} == {"S126"}
    assert [names[sum(start <= d.span.line for start in starts) - 1] for d in found] == names
