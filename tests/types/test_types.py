"""The types stage. Each rule has a program it rejects and a close variant that it accepts."""
from __future__ import annotations

import ast
import sys
import textwrap

import pytest

from sibon.tool.cli import fix_text
from sibon.tool.rules import RULES
from sibon.tool.source import SourceFile
from sibon.tool.stages import check
from sibon.tool.surface.subset import check_source
from sibon.tool.types.exprs import Expressions
from sibon.tool.types.ty import INT, Ty

PRELUDE = """\
# sibon: 2027
from __future__ import annotations
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from enum import Enum
from typing import Annotated, Literal, NewType, Protocol, Self, assert_never

from annotated_types import Ge, MinLen

from sibon import (
    SPEC, Capability, Mut, Own, clone, decreases, done, ensures, ghost, implements, implies, invariant, lemma, mutating, old, raises, requires,
    trace, trusted,
)
from sibon.aio import gather, gather_all


class Clock(Capability, Protocol):
    def now(self) -> int:
        raise NotImplementedError

    @mutating
    def tick(self, by: int) -> int:
        raise NotImplementedError

    async def sleep(self, n: int) -> int:
        raise NotImplementedError


async def one(x: int) -> int:
    return x


async def grow(xs: Mut[list[int]], x: int) -> int:
    xs.append(x)
    return x


@dataclass(frozen=True, slots=True)
class Circle:
    radius: int


@dataclass(frozen=True, slots=True)
class Square:
    side: int
    label: str | None = None

    def area(self) -> int:
        return self.side * self.side


type Shape = Circle | Square

UserId = NewType("UserId", int)
OrderId = NewType("OrderId", int)


class Light(Enum):
    RED = "red"
    GREEN = "green"


class Refused(Exception):
    pass


@dataclass(eq=False)
class Limited(Exception):
    retry_after: int


@dataclass(slots=True)
class Box:
    items: list[int]
    best: int | None = None

    def size(self) -> int:
        return len(self.items)

    @mutating
    def put(self, x: int) -> int:
        self.items.append(x)
        self.best = x
        return len(self.items)


def last[Item](xs: list[Item]) -> Item | None:
    return xs[-1] if len(xs) > 0 else None


def same[Item](x: Item, y: Item) -> bool:
    return x == y


def push(xs: Mut[list[int]], x: int) -> int:
    xs.append(x)
    return len(xs)


def consume(xs: Own[list[int]]) -> int:
    return len(xs)


def checked(x: int) -> int:
    if SPEC:
        raises(Refused, x < 0)
    if x < 0:
        raise Refused
    return x


"""


def module(body: str) -> SourceFile:
    return SourceFile("t.py", PRELUDE + textwrap.dedent(body).strip("\n") + "\n")


def codes(body: str) -> list[str]:
    src = module(body)
    assert [d.render() for d in check_source(src)] == [], "the syntax stage must accept the program"
    return [d.code for d in check(src)]


# (code, rejected, accepted)
PROPERTIES = """\
@dataclass(slots=True)
class A:
    n: int | None
    @property
    def m(self) -> int | None:
        return self.n
    @property
    def rows(self) -> list[int]:
        return []
"""

OPERATORS = """\
@dataclass(frozen=True, slots=True)
class V:
    n: int
    def __add__(self, other: V) -> V:
        return V(self.n + other.n)
    def __neg__(self) -> V:
        return V(-self.n)
    def __lt__(self, other: V) -> bool:
        return self.n < other.n
    def __contains__(self, x: int) -> bool:
        return x == self.n
    def __getitem__(self, i: int) -> int:
        return i
    def __len__(self) -> int:
        return 1
    def __str__(self) -> str:
        return "V"
"""

ENUM = "class E(Enum):\n    X = 1\n    Y = 2\n"

PAIRS: list[tuple[str, str, str]] = [
    ("U001", "def f(xs: bytes) -> int:\n    return 0", "def f(xs: list[int]) -> int:\n    return 0"),
    ("U001", "@trusted\nasync def f() -> int:\n    return 0", "async def f() -> int:\n    return 0"),
    ("U001", "class Sized(Protocol):\n    def size(self) -> int: ...", "@dataclass(slots=True)\nclass Sized:\n    size: int"),
    ("U001", "def f(xs: list[Annotated[int, Ge(0)]]) -> int:\n    return 0",
     "def f(xs: tuple[Annotated[int, Ge(0)], ...]) -> int:\n    return 0"),
    ("U001", "@lemma\n@trusted\ndef f(n: int) -> None:\n    pass", "@trusted\ndef f(n: int) -> None:\n    pass"),
    ("S427", "@trusted\ndef f(xs: list[int]) -> int:\n    return 0", "@trusted\ndef f(xs: tuple[int, ...]) -> int:\n    return 0"),
    ("S427", "@trusted\ndef f(x: int) -> dict[str, int]:\n    return {}",
     "@trusted\ndef f(x: int) -> tuple[tuple[str, int], ...]:\n    return ()"),
    ("S427", "@trusted\ndef f(g: Callable[[int], int]) -> int:\n    return g(0)", "@trusted\ndef f(x: int) -> int:\n    return x"),
    ("S428", "def g(x: int) -> int:\n    return f(x) + 1\n@trusted\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == g(x))\n"
     "    return x",
     "def g(x: int) -> int:\n    return x + 1\n@trusted\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == g(x))\n"
     "    return x + 1"),
    ("S401", "@trusted\ndef f(x: int) -> int:\n    import json\n    return x\ndef g() -> int:\n    return json",
     "@trusted\ndef f(x: int) -> int:\n    import json\n    return json.loads(open(str(x)).read())"),
    ("S411", "@trusted\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == 'a')\n    return x",
     "@trusted\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == 1)\n    return 'a'"),
    ("S401", "def f() -> int:\n    return missing", "MISSING = 1\ndef f() -> int:\n    return MISSING"),
    ("S401", "def f(xs: list[int]) -> int:\n    for _ in xs:\n        return _\n    return 0",
     "def f(xs: list[int]) -> int:\n    for x in xs:\n        return x\n    return 0"),
    ("S401", "def f(_: int) -> int:\n    return _", "def f(_: int) -> int:\n    return 0"),
    ("S402", "def f(x: int = LIMIT) -> int:\n    return x\nLIMIT = 3", "LIMIT = 3\ndef f(x: int = LIMIT) -> int:\n    return x"),
    ("S402", "def f(xs: list[int], z: int) -> list[int]:\n    return [x for x in xs if x > z for z in xs]",
     "def f(xs: list[int], z: int) -> list[int]:\n    return [x for x in xs if x > z for y in xs]"),
    ("S402", "def f(c: bool) -> int:\n    if c:\n        x = 1\n    return x",
     "def f(c: bool) -> int:\n    if c:\n        x = 1\n    else:\n        x = 2\n    return x"),
    ("S402", "def f(xs: list[int]) -> int:\n    for x in xs:\n        y = x\n    return y",
     "def f(xs: list[int]) -> int:\n    y = 0\n    for x in xs:\n        y = x\n    return y"),
    ("S402", "def f(d: dict[int, int]) -> int:\n    try:\n        x = d[0]\n    except KeyError:\n        pass\n    return x",
     "def f(d: dict[int, int]) -> int:\n    try:\n        x = d[0]\n    except KeyError:\n        x = 0\n    return x"),
    ("S403", "def f() -> int:\n    x: int = 1\n    x: int = 2\n    return x", "def f() -> int:\n    x: int = 1\n    x = 2\n    return x"),
    ("S403", "def f() -> int:\n    return 1\ndef f() -> int:\n    return 2",
     "def f() -> int:\n    return 1\ndef g() -> int:\n    return 2"),
    ("S403", "from dataclasses import field\ndef field(x: int) -> int:\n    return x", "def field(x: int) -> int:\n    return x"),
    ("S403", "def f(xs: list[int]) -> list[int]:\n    return [x for x in xs for x in range(x)]",
     "def f(xs: list[int]) -> list[int]:\n    return [y for x in xs for y in range(x)]"),
    ("S139", "def f(p: Mut[int | list[int]]) -> None:\n    if isinstance(p, int):\n        p += 1",
     "def f(p: Mut[int | list[int]]) -> None:\n    if isinstance(p, list):\n        p += [1]"),
    ("S404", "def f(x) -> int:\n    return 0", "def f(x: int) -> int:\n    return 0"),
    ("S404", "def f(x: int):\n    return None", "def f(x: int) -> None:\n    return None"),
    ("S404", "def f(xs: list) -> int:\n    return 0", "def f(xs: list[str]) -> int:\n    return 0"),
    ("S404", "type T = tuple[T, ...]\ndef f(t: T) -> int:\n    return 0", "type T = tuple[int, ...]\ndef f(t: T) -> int:\n    return 0"),
    ("S405", "from typing import Union\ndef f(x: Union[int, bool]) -> int:\n    return 0",
     "from typing import Optional, Union\ndef f(x: Union[int, str], y: Optional[int]) -> int | None:\n    return y"),
    ("S405", "def f(x: int | bool) -> int:\n    return 0", "def f(x: int | str) -> int:\n    return 0"),
    ("S405", "def f(x: set[int] | frozenset[int]) -> int:\n    return 0", "def f(x: set[int] | None) -> int:\n    return 0"),
    ("S405", "def f(x: tuple[int, ...] | tuple[str, ...]) -> int:\n    return 0",
     "def f(x: tuple[int, ...] | list[str]) -> int:\n    return 0"),
    ("S405", "type A = int | None\ntype B = bool | None\ndef f(x: A | B) -> int:\n    return 0",
     "type A = int | None\ntype B = str | None\ndef f(x: A | B) -> int:\n    return 0"),
    ("S406", "def f(xs: Mut[tuple[int, ...]]) -> int:\n    return 0", "def f(xs: Mut[list[int]]) -> int:\n    return 0"),
    ("S406", "def f(xs: list[int]) -> Sequence[int]:\n    return xs.copy()", "def f(xs: Sequence[int]) -> int:\n    return len(xs)"),
    ("S406", "def f(xs: Sequence[int]) -> int:\n    ys = xs\n    return len(ys)",
     "def f(xs: Sequence[int]) -> int:\n    ys = tuple(xs)\n    return len(ys)"),
    ("S407", "def f(d: dict[list[int], int]) -> int:\n    return 0", "def f(d: dict[tuple[int, ...], int]) -> int:\n    return 0"),
    ("S407", "@dataclass(frozen=True, slots=True)\nclass R:\n    xs: list[int]",
     "@dataclass(frozen=True, slots=True)\nclass R:\n    xs: tuple[int, ...]"),
    ("S407", "type Row = list[int]\nROWS: dict[str, Row] = {}", "ROWS: dict[str, tuple[int, ...]] = {}"),
    ("S410", "SIZES: list[int] = (1, 2)", "SIZES: Sequence[int] = (1, 2)"),
    ("S410", "SIZES = {'a': 1}\n\ndef f() -> dict[str, int]:\n    return SIZES", "SIZES = {'a': 1}\n\ndef f() -> dict[str, int]:\n    return dict(SIZES)"),
    ("S410", "SIZES = [1]\n\ndef g(xs: Mut[list[int]]) -> None:\n    xs.append(1)\n\ndef f() -> None:\n    g(SIZES)",
     "SIZES = [1]\n\ndef g(xs: Sequence[int]) -> int:\n    return len(xs)\n\ndef f() -> int:\n    return g(SIZES)"),
    ("S414", "SIZES = {'a': 1}\n\ndef f() -> None:\n    SIZES['b'] = 2", "SIZES = {'a': 1}\n\ndef f() -> int:\n    return SIZES['a']"),
    ("S414", "SIZES = [1]\n\ndef f() -> None:\n    SIZES.append(2)", "SIZES = [1]\n\ndef f() -> int:\n    return SIZES.count(2)"),
    ("S406", "SIZES = {'a': 1}\n\ndef f() -> int:\n    s = SIZES\n    return len(s)", "SIZES = {'a': 1}\n\ndef f() -> int:\n    return len(SIZES)"),
    ("S406", "SIZES = [1]\n\ndef f() -> int:\n    s = (SIZES, 1)\n    return s[1]", "SIZES = [1]\n\ndef f() -> int:\n    return SIZES[0]"),
    ("S407", "NOTHING: list[int] | None = None", "NOTHING: tuple[int, ...] | None = None"),
    ("C408", "def f() -> int:\n    best = None\n    return 0", "def f() -> int:\n    best: int | None = None\n    return 0"),
    ("C408", "def f() -> int:\n    xs = []\n    return len(xs)", "def f() -> int:\n    xs: list[int] = []\n    return len(xs)"),
    ("C408", "def f(b: bool) -> int:\n    xs = [] if b else []\n    return len(xs)",
     "def f(b: bool) -> int:\n    xs = [1] if b else []\n    return len(xs)"),
    ("C409", "def f(xs: list[int]) -> int:\n    sorted(xs)\n    return 0", "def f(xs: Mut[list[int]]) -> int:\n    xs.sort()\n    return 0"),
    ("C409", "def f(x: int) -> int:\n    x == 1\n    return 0", "def f(x: int) -> int:\n    _ = x == 1\n    return 0"),
    ("S410", "def f(x: int) -> str:\n    return x", "def f(x: int) -> str:\n    return str(x)"),
    ("S410", "def f(x: int | None) -> int:\n    return x", "def f(x: int | None) -> int:\n    return x if x is not None else 0"),
    ("S410", "def f(xs: list[int]) -> list[int | None]:\n    return xs.copy()",
     "def f(xs: list[int]) -> list[int | None]:\n    return [x for x in xs]"),
    ("S410", "def f(b: bool) -> bool:\n    return isinstance(b, int)", "def f(b: bool | str) -> bool:\n    return isinstance(b, bool)"),
    ("S410", "def f(b: bool) -> int:\n    match b:\n        case 1:\n            return 1\n        case _:\n            return 0",
     "def f(b: bool) -> int:\n    match b:\n        case True:\n            return 1\n        case False:\n            return 0"),
    ("S410", "def f(s: str) -> int:\n    return sum(c == 'a' for c in s)", "def f(s: str) -> int:\n    return sum(int(c == 'a') for c in s)"),
    ("S411", "def f(a: Sequence[int], b: Sequence[int]) -> bool:\n    return a == b",
     "def f(a: Sequence[int], b: Sequence[int]) -> bool:\n    return tuple(a) == tuple(b)"),
    ("S411", "def f(a: int, b: str) -> bool:\n    return a == b", "def f(a: int, b: str) -> bool:\n    return str(a) == b"),
    ("S411", "def f(a: bool) -> bool:\n    return a == 1", "def f(a: int | None) -> bool:\n    return a == 1"),
    ("S411", "def f(a: str, xs: list[int]) -> bool:\n    return a in xs", "def f(a: str, xs: list[str]) -> bool:\n    return a in xs"),
    ("S411", "def f(a: int) -> bool:\n    return a in (2, True)", "def f(a: int) -> bool:\n    return a in (2, 1)"),
    ("S411", "def f(a: list[int], b: list[bool]) -> bool:\n    return a in ([1], b)", "def f(a: list[int], b: str) -> bool:\n    return a in ([1], b)"),
    ("S412", "def f(a: tuple[int], b: tuple[str, int]) -> bool:\n    return a < b", "def f(a: tuple[int], b: tuple[int, str]) -> bool:\n    return a < b"),
    ("S410", "def f(xs: list[int]) -> None:\n    raise ValueError('n', xs)", "def f(xs: tuple[int, ...]) -> None:\n    raise ValueError('n', xs)"),
    ("S412", "def f(a: list[int], b: list[int]) -> bool:\n    return a < b", "def f(a: tuple[int, str], b: tuple[int, str]) -> bool:\n    return a < b"),
    ("S412", "def f(xs: list[Circle]) -> list[Circle]:\n    return sorted(xs)",
     "def f(xs: list[Circle]) -> list[Circle]:\n    return sorted(xs, key=lambda c: c.radius)"),
    ("C413", "def f(xs: list[int]) -> None:\n    if SPEC:\n        requires(xs)", "def f(xs: list[int]) -> None:\n    if SPEC:\n        requires(len(xs) > 0)"),
    ("C413", "def f(x: int | None) -> int:\n    if x:\n        return 1\n    return 0", "def f(x: str | None) -> int:\n    if x:\n        return len(x)\n    return 0"),
    ("C413", "def f(x: int | None) -> int:\n    return x or 10", "def f(x: int | None) -> int:\n    return x or 0"),
    ("C413", "def f(c: Circle) -> int:\n    if c:\n        return 1\n    return 0", "def f(c: Circle | None) -> int:\n    if c:\n        return c.radius\n    return 0"),
    ("S410", "def f(a: bool, b: str) -> bool:\n    return a and b", "def f(a: bool, b: str) -> int:\n    return 1 if a and b else 0"),
    ("C413", "def f(xs: tuple[int, int]) -> int:\n    if xs:\n        return 1\n    return 0", "def f(xs: tuple[int, int] | None) -> int:\n    if xs:\n        return xs[0]\n    return 0"),
    ("C413", "def f[T](x: T | None) -> int:\n    if x:\n        return 1\n    return 0", "def f[T](x: T | None) -> int:\n    if x is not None:\n        return 1\n    return 0"),
    ("S410", "def f(a: str, b: str) -> bool:\n    return a or b", "def f(a: bool, b: bool) -> bool:\n    return a or b"),
    ("S414", "def f(s: str) -> str:\n    return s.expandtabs(3)", "def f(s: str) -> str:\n    return s.upper()"),
    ("S414", "def f(c: Circle) -> int:\n    return c.side", "def f(c: Circle) -> int:\n    return c.radius"),
    ("S414", "def f(c: Circle) -> int:\n    return c.radius()", "def f(c: Circle) -> int:\n    return c.radius"),
    ("S414", "def f(c: Circle) -> None:\n    del c[0]", "def f(xs: Mut[list[int]], d: Mut[dict[int, int]]) -> None:\n    del xs[0], d[1]"),
    ("S410", "def f(d: Mut[dict[int, int]]) -> None:\n    del d['a']", "def f(d: Mut[dict[str, int]]) -> None:\n    del d['a']"),
    ("S414", "def f(xs: Sequence[int]) -> None:\n    xs[0] = 1", "def f(xs: Mut[list[int]]) -> None:\n    xs[0] = 1"),
    ("S414", "def f() -> int:\n    try:\n        raise Limited(3)\n    except Limited as e:\n        return len(e.args)",
     "def f() -> int:\n    try:\n        raise Limited(3)\n    except Limited as e:\n        return e.retry_after"),
    ("S415", "def f() -> Circle:\n    return Circle(1, 2)", "def f() -> Circle:\n    return Circle(1)"),
    ("S415", "def f() -> Square:\n    return Square(label='a')", "def f() -> Square:\n    return Square(1, label='a')"),
    ("S415", "def f(xs: list[int]) -> int:\n    return sum(xs, 1, start=1)", "def f(xs: list[int]) -> int:\n    return sum(xs, start=1)"),
    ("S415", "def f(xs: list[int]) -> None:\n    for _ in enumerate(xs, 1, start=1):\n        pass",
     "def f(xs: list[int]) -> None:\n    for _ in enumerate(xs, start=1):\n        pass"),
    ("S415", "def f(d: dict[int, int]) -> None:\n    for _ in d.items(1):\n        pass", "def f(d: dict[int, int]) -> None:\n    for _ in d.items():\n        pass"),
    ("S415", "def f(xs: list[int]) -> None:\n    for _ in zip(xs, xs, strict=True, bad=1):\n        pass",
     "def f(xs: list[int]) -> None:\n    for _ in zip(xs, xs, strict=True):\n        pass"),
    ("S415", "def f() -> int:\n    n = push([1], 2)\n    return n", "def f() -> int:\n    xs = [1]\n    n = push(xs, 2)\n    return n"),
    ("S416", "def f(xs: Mut[list[int]]) -> int:\n    return len(xs) + push(xs, 1)", "def f(xs: Mut[list[int]]) -> int:\n    return 1 + push(xs, 1)"),
    ("S416", "def f(xs: Mut[list[int]]) -> int:\n    return xs.pop() - xs.pop()",
     "def f(xs: Mut[list[int]]) -> int:\n    a = xs.pop()\n    b = xs.pop()\n    return a - b"),
    ("S416", "def f(xs: Mut[list[int]]) -> int:\n    assert push(xs, 1) > 0\n    return 0",
     "def f(xs: Mut[list[int]]) -> int:\n    n = push(xs, 1)\n    assert n > 0\n    return 0"),
    ("S410", "def f(xs: set[int]) -> int:\n    a, b = xs\n    return a", "def f(xs: list[int]) -> int:\n    a, b = xs\n    return a"),
    ("S410", "def f(xs: list[list[int]]) -> int:\n    return sum(a for a, b in xs)", "def f(xs: list[tuple[int, int]]) -> int:\n    return sum(a for a, b in xs)"),
    ("S425", "def f(xs: list[list[int]]) -> int:\n    a, b = xs\n    return len(a)", "def f(xs: list[list[int]]) -> int:\n    a, b = xs[0]\n    return a"),
    ("S425", "def f(d: Mut[dict[str, list[int]]]) -> None:\n    row = d.setdefault('a', [1])\n    row.append(2)",
     "def f(d: Mut[dict[str, list[int]]]) -> None:\n    row = d.setdefault('a', [])\n    row.append(2)"),
    ("S416", "def f(xs: Mut[list[int]], n: int) -> int:\n    return xs.pop() if n > 0 else 0",
     "def f(xs: Mut[list[int]], n: int) -> int:\n    return n if xs.pop() > 0 and n > 0 else 0"),
    ("S416", "def f(xs: Mut[list[int]]) -> None:\n    while xs.pop() > 0:\n        pass",
     "def f(xs: Mut[list[int]]) -> None:\n    if xs.pop() > 0:\n        pass"),
    ("S416", "def f(xs: Mut[list[int]]) -> int:\n    return max(xs[0], xs.pop())", "def f(xs: Mut[list[int]]) -> int:\n    return max(1, xs.pop())"),
    ("S416", "def f(xs: Mut[list[int]]) -> None:\n    xs[0] += xs.pop()", "def f(xs: Mut[list[int]]) -> None:\n    xs[0] = xs.pop() + 1"),
    ("S416", "def f(b: Mut[Box]) -> None:\n    b.items[0] += b.items.pop()", "def f(b: Mut[Box]) -> None:\n    b.best = b.items.pop() + 1"),
    ("S417", "def f(xs: list[int]) -> int:\n    g = xs.count\n    return g(1)", "def f(xs: list[int]) -> int:\n    n = xs.count(1)\n    return n"),
    ("S417", "LIMIT = 3\ndef f() -> int:\n    return LIMIT()", "LIMIT = 3\ndef f() -> int:\n    return LIMIT"),
    ("S417", "def f(g: Callable[[int], int]) -> int:\n    return 0\ndef h() -> int:\n    return f(checked)",
     "def f(g: Callable[[int], int]) -> int:\n    return 0\ndef h() -> int:\n    return f(abs)"),
    ("S418", "def app(g: Callable[[int], int], n: int) -> int:\n    return g(n)\n"
             "def even(n: int) -> int:\n    return odd(n)\ndef odd(n: int) -> int:\n    return app(even, n)",
     "def app(g: Callable[[int], int], n: int) -> int:\n    return g(n)\n"
     "def even(n: int) -> int:\n    return n\ndef odd(n: int) -> int:\n    return app(even, n)"),
    ("S419", "def f(n: int, b: bool) -> int:\n    return n + b", "def f(n: int, b: bool) -> int:\n    return n + int(b)"),
    ("S419", "def f() -> list[int]:\n    return [1] * [2]", "def f() -> list[int]:\n    return [1] * 2"),
    ("S419", "def f(a: bool, b: bool) -> bool:\n    return a & b", "def f(a: int, b: int) -> int:\n    return a & b | ~a ^ b << 2"),
    ("S410", "def f(flag: bool) -> None:\n    if SPEC:\n        decreases(flag)", "def f(xs: list[int]) -> None:\n    if SPEC:\n        decreases(xs)"),
    ("S419", "def f(a: list[int], b: list[str]) -> list[int]:\n    return [*a, *b]", "def f(a: list[int], b: list[int]) -> list[int]:\n    return [*a, *b]"),
    ("S425", "def f(a: list[list[int]]) -> list[list[int]]:\n    return [*a]", "def f(a: list[list[int]]) -> list[list[int]]:\n    return [clone(row) for row in a]"),
    ("S425", "def f(d: dict[str, list[int]]) -> dict[str, list[int]]:\n    return {**d, 'a': [1]}",
     "def f(d: dict[str, int]) -> dict[str, int]:\n    return {**d, 'a': 1}"),
    ("S414", "def f(rows: list[tuple[int, int, int]], i: int) -> tuple[int, int]:\n    return rows[abs(i)][1:]",
     "def f(rows: list[tuple[int, int, int]], i: int) -> tuple[int, int]:\n    return rows[i][1:]"),
    ("S414", "def f(row: tuple[int, int]) -> int:\n    return len(row[2:])", "def f(row: tuple[int, int]) -> int:\n    return len(row[1:])"),
    ("S419", "def f(row: tuple[int, int, int], n: int) -> tuple[int, ...]:\n    return row[n:]",
     "def f(row: tuple[int, int, int], n: int) -> tuple[int, int]:\n    return row[-2:]"),
    ("S419", "def f(d: dict[str, int] | None) -> int:\n    return d['a']",
     "def f(d: dict[str, int] | None) -> int:\n    if d is None:\n        return 0\n    return d['a']"),
    ("S420", "def f(s: Shape) -> int:\n    match s:\n        case Circle(r):\n            return r",
     "def f(s: Shape) -> int:\n    match s:\n        case Circle(r):\n            return r\n        case Square(side=n):\n            return n"),
    ("S420", "def f(s: Shape) -> int:\n    match s:\n        case Circle(r) if r > 0:\n            return r\n"
             "        case Square():\n            return 0",
     "def f(s: Shape) -> int:\n    match s:\n        case Circle(r) if r > 0:\n            return r\n"
     "        case Square() | Circle():\n            return 0"),
    ("S420", "def f(s: Shape) -> int:\n    match s:\n        case Circle(r):\n            return r\n        case _:\n            assert_never(s)",
     "def f(s: Shape) -> int:\n    match s:\n        case Circle(r):\n            return r\n        case Square():\n"
     "            return 0\n        case _:\n            assert_never(s)"),
    ("S420", "def f(x: Light) -> int:\n    match x:\n        case Light.RED:\n            return 1",
     "def f(x: Light) -> int:\n    match x:\n        case Light.RED:\n            return 1\n        case Light.GREEN:\n            return 2"),
    ("S411", "def f(x: Light) -> bool:\n    return x == 'red'", "def f(x: Light) -> bool:\n    return x.value == 'red'"),
    ("S412", "def f(x: Light) -> bool:\n    return x < Light.RED", "def f(x: Light) -> bool:\n    return x.name < Light.RED.name"),
    ("S111", "def f(c: Circle) -> bool:\n    return c.radius is 3", "def f(a: Light, b: Light) -> bool:\n    return a is Light.RED or Light.GREEN is not b"),
    ("S403", "class Bad(Enum):\n    A = 1\n    def value(self) -> int:\n        return 1", "class Good(Enum):\n    A = 1\n    def number(self) -> int:\n        return self.value"),
    ("S414", "class Bad(Enum):\n    A = 1\n    @mutating\n    def m(self) -> None:\n        pass", "class Good(Enum):\n    A = 1\n    def m(self) -> None:\n        pass"),
    ("S414", "@dataclass(slots=True)\nclass A:\n    n: int\n    @staticmethod\n    def of(n: int) -> A:\n        return A(n)\ndef f(a: A) -> A:\n    return a.of(1)",
     "@dataclass(slots=True)\nclass A:\n    n: int\n    @staticmethod\n    def of(n: int) -> A:\n        return A(n)\ndef f() -> A:\n    return A.of(1)"),
    ("S414", "@dataclass(slots=True)\nclass A:\n    n: int\n    def m(self) -> int:\n        return self.n\ndef f(a: A) -> int:\n    return A.m(a)",
     "@dataclass(slots=True)\nclass A:\n    n: int\n    def m(self) -> int:\n        return self.n\ndef f(a: A) -> int:\n    return a.m()"),
    ("S424", "@dataclass(slots=True)\nclass A:\n    n: int\n    @staticmethod\n    @mutating\n    def m() -> int:\n        return 1",
     "@dataclass(slots=True)\nclass A:\n    n: int\n    @staticmethod\n    def m() -> int:\n        return 1"),
    ("S410", PROPERTIES + "def f(a: A) -> int:\n    return a.m if a.m is not None else 0",
     PROPERTIES + "def f(a: A) -> int:\n    m = a.m\n    return m if m is not None else 0"),
    ("S404", "@dataclass(slots=True)\nclass B:\n    n: int\n    def __len__(self, n: int) -> int:\n        return n",
     "@dataclass(slots=True)\nclass B:\n    n: int\n    def __len__(self) -> int:\n        return 1"),
    ("S404", "@dataclass(slots=True)\nclass B:\n    n: int\n    def __add__(self, a: int, b: int) -> int:\n        return a",
     "@dataclass(slots=True)\nclass B:\n    n: int\n    def __add__(self, a: int) -> int:\n        return a"),
    ("S404", "@dataclass(slots=True)\nclass B:\n    n: int\n    @mutating\n    def __getitem__(self, i: int) -> int:\n        return i",
     "@dataclass(slots=True)\nclass B:\n    n: int\n    def __getitem__(self, i: int) -> int:\n        return i"),
    ("S139", "@dataclass(slots=True)\nclass M:\n    n: int\n    def __add__(self, k: int) -> M:\n        return M(self.n + k)\ndef f(a: Mut[M]) -> None:\n    a += 1",
     "@dataclass(slots=True)\nclass M:\n    n: int\n    def __add__(self, k: int) -> M:\n        return M(self.n + k)\ndef f(a: M) -> M:\n    a += 1\n    return a"),
    ("S410", "@dataclass(slots=True)\nclass C:\n    n: int\n    def area(self) -> int:\n        return self.n\n@dataclass(slots=True)\nclass D:\n    n: int\n    def area(self) -> int:\n        return 1\n    def only(self) -> int:\n        return 1\ndef f(xs: list[C | D]) -> int:\n    return xs[0].area()",
     "@dataclass(slots=True)\nclass C:\n    n: int\n    def area(self) -> int:\n        return self.n\n@dataclass(slots=True)\nclass D:\n    n: int\n    def area(self) -> int:\n        return 1\n    def only(self) -> int:\n        return 1\ndef f(xs: list[C | D]) -> int:\n    x = xs[0]\n    return x.area() + x.n"),
    ("S410", "@dataclass(slots=True)\nclass C:\n    n: int\n    def area(self) -> int:\n        return self.n\n@dataclass(slots=True)\nclass D:\n    n: int\n    def area(self) -> int:\n        return 1\n    def only(self) -> int:\n        return 1\ndef f(x: C | D) -> int:\n    return x.only()",
     "@dataclass(slots=True)\nclass C:\n    n: int\n    def area(self) -> int:\n        return self.n\n@dataclass(slots=True)\nclass D:\n    n: int\n    def area(self) -> int:\n        return 1\n    def only(self) -> int:\n        return 1\ndef f(x: C | D) -> int:\n    return x.only() if isinstance(x, D) else x.area()"),
    ("S415", OPERATORS + "def f(a: V) -> None:\n    trace(a)", OPERATORS + "def f(a: V) -> None:\n    trace(str(a), a.n)"),
    ("U001", "@dataclass(eq=False)\nclass Bad(Exception):\n    n: int\nclass Worse(Bad):\n    pass", "class Bad(Exception):\n    pass\n@dataclass(eq=False)\nclass Worse(Bad):\n    n: int"),
    ("U001", "class Bad(Exception):\n    def __str__(self) -> str:\n        return ''", "class Bad(Exception):\n    pass"),
    ("U001", ENUM + "    @classmethod\n    def f(cls) -> Self:\n        return Self.X", ENUM + "    @classmethod\n    def f(cls) -> Self:\n        return cls.X"),
    ("U001", ENUM + "    @classmethod\n    def f(cls=1) -> int:\n        return 1", ENUM + "    @classmethod\n    def f(cls, n: int = 1) -> int:\n        return n"),
    ("S403", ENUM + "    mro = 3", ENUM + "    def mro(self) -> int:\n        return 1"),
    ("S414", PROPERTIES + "def f(a: A) -> list[int]:\n    return a.rows()",
     PROPERTIES + "def f(a: A) -> list[int]:\n    return a.rows"),
    ("S414", PROPERTIES + "def f(a: Mut[A]) -> None:\n    a.m = 1",
     PROPERTIES + "def f(a: Mut[A]) -> None:\n    a.n = 1"),
    ("S415", PROPERTIES + "def f(a: Mut[A]) -> None:\n    a.rows.append(1)",
     PROPERTIES + "def f(a: A) -> None:\n    rows = a.rows\n    rows.append(1)"),
    ("S417", PROPERTIES + "def f(a: A, xs: list[int]) -> list[int]:\n    return sorted(xs, key=a.m)",
     PROPERTIES + "def f(a: A, xs: list[int]) -> list[int]:\n    return sorted(xs, key=lambda x: x)"),
    ("S424", "@dataclass(slots=True)\nclass A:\n    n: int\n    @property\n    def m(self, k: int) -> int:\n        return k",
     "@dataclass(slots=True)\nclass A:\n    n: int\n    @classmethod\n    def m(cls, k: int) -> Self:\n        return cls(k)"),
    ("S138", "@dataclass(slots=True)\nclass A:\n    n: int\n    @ghost\n    @property\n    def m(self) -> int:\n        return 1",
     "@dataclass(slots=True)\nclass A:\n    n: int\n    @property\n    @ghost\n    def m(self) -> int:\n        return 1"),
    ("U001", "@dataclass(slots=True)\nclass A:\n    n: int\n    @classmethod\n    def m(cls, k: int) -> int:\n        cls = k\n        return cls",
     "@dataclass(slots=True)\nclass A:\n    n: int\n    @classmethod\n    def m(cls, k: int) -> int:\n        return cls(k).n"),
    ("U001", "@dataclass(slots=True)\nclass A[T]:\n    n: T\n    @staticmethod\n    def m() -> int:\n        return 1",
     "@dataclass(slots=True)\nclass A[T]:\n    n: T\n    def m(self) -> int:\n        return 1"),
    ("S405", "class Bad(Enum):\n    A = 1\n    B = 1", "class Bad(Enum):\n    A = 1\n    B = 2"),
    ("U001", "def f(s: str) -> Light:\n    return Light(s)", "def f(s: str) -> Light:\n    return Light.RED if s == 'red' else Light.GREEN"),
    ("S429", "def f(s: set[int]) -> int:\n    n = 0\n    for x in s:\n        n = x\n    return n",
     "def f(s: set[int]) -> int:\n    n = 0\n    for x in sorted(s):\n        n = x\n    return n"),
    ("S429", "def f(s: frozenset[str]) -> list[str]:\n    return sorted(s, key=len)", "def f(s: frozenset[str]) -> list[str]:\n    return sorted(s)"),
    ("S429", "def f(s: set[int]) -> dict[int, int]:\n    return {x: 1 for x in s}", "def f(s: set[int]) -> set[int]:\n    return {x + 1 for x in s}"),
    ("S429", "def f(s: set[str]) -> str:\n    return ','.join(s)", "def f(s: set[str]) -> int:\n    return sum(len(x) for x in s)"),
    ("S410", "@dataclass(frozen=True, slots=True)\nclass Tag:\n    names: frozenset[str] = frozenset({1})",
     "@dataclass(frozen=True, slots=True)\nclass Tag:\n    names: frozenset[str] = frozenset({'a'})"),
    ("S407", "def f(xs: list[int]) -> int:\n    return len({xs})", "def f(xs: list[int]) -> int:\n    return len({tuple(xs)})"),
    ("S410", "def f(s: set[int]) -> frozenset[int]:\n    return s", "def f(s: set[int]) -> frozenset[int]:\n    return frozenset(s)"),
    ("S414", "def f(s: Mut[set[int]]) -> int:\n    x = s.pop()\n    return x", "def f(s: Mut[set[int]]) -> int:\n    x = min(s)\n    s.remove(x)\n    return x"),
    ("C408", "def f() -> int:\n    s = set()\n    return len(s)", "def f() -> int:\n    s: set[int] = set()\n    return len(s)"),
    ("S421", "def f(x: int) -> int:\n    if x > 0:\n        return 1", "def f(x: int) -> int:\n    if x > 0:\n        return 1\n    raise Refused"),
    ("S421", "def f(x: int) -> int:\n    while x > 0:\n        return 1", "def f(x: int) -> int:\n    while True:\n        return 1"),
    ("S422", "def f() -> int:\n    raise Circle(1)", "def f() -> int:\n    raise Limited(1)"),
    ("S422", "def f() -> int:\n    if SPEC:\n        raises(AssertionError)\n    return 1",
     "def f() -> int:\n    if SPEC:\n        raises(KeyError)\n    return 1"),
    ("S423", "def f(x: int) -> int:\n    y = 0\n    try:\n        y = 1\n    finally:\n        y = checked(x)\n    return y",
     "def f(x: int) -> int:\n    y = 0\n    try:\n        y = 1\n    finally:\n        y = abs(x)\n    return y"),
    ("S424", "def f(x: int) -> int:\n    if SPEC:\n        requires(old(x) > 0)\n    return x",
     "def f(x: int) -> int:\n    if SPEC:\n        ensures(old(x) > 0)\n    return x"),
    ("S424", "def f(xs: Own[list[int]]) -> int:\n    if SPEC:\n        ensures(lambda r: r == len(xs))\n    return len(xs)",
     "def f(xs: Own[list[int]]) -> int:\n    if SPEC:\n        ensures(lambda r: r == len(old(xs)))\n    return len(xs)"),
    ("S424", "def f(xs: list[int], ys: list[int]) -> int:\n    n = 0\n    for x in xs:\n        if SPEC:\n"
             "            invariant(n == len(done(ys)))\n        n += 1\n    return n",
     "def f(xs: list[int], ys: list[int]) -> int:\n    n = 0\n    for x in xs:\n        if SPEC:\n"
     "            invariant(n == len(done(xs)))\n        n += 1\n    return n"),
    ("S424", "@ghost\ndef g(x: int) -> int:\n    return x\ndef f(x: int) -> int:\n    return g(x)",
     "@ghost\ndef g(x: int) -> int:\n    return x\ndef f(x: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == g(x))\n    return x"),
    ("S417", "@ghost\ndef g(x: int) -> bool:\n    return x > 0\ndef a(p: Callable[[int], bool]) -> bool:\n    return p(1)\n"
             "def f() -> bool:\n    return a(g)",
     "@ghost\ndef g(x: int) -> bool:\n    return x > 0\ndef a(p: Callable[[int], bool]) -> bool:\n    return p(1)\n"
     "def f() -> bool:\n    if SPEC:\n        ensures(lambda r: r == a(g))\n    return True"),
    ("S424", "@lemma\ndef l(x: int) -> None:\n    if SPEC:\n        ensures(x == x)\ndef f(x: int) -> int:\n    l(x)\n    return x",
     "@lemma\ndef l(x: int) -> None:\n    if SPEC:\n        ensures(x == x)\ndef f(x: int) -> int:\n    y = x\n    if SPEC:\n"
     "        l(x)\n    return y"),
    ("S425", "def f(xs: list[list[int]]) -> list[list[int]]:\n    return xs.copy()",
     "def f(xs: list[list[int]]) -> list[list[int]]:\n    return clone(xs)"),
    ("S425", "def f(xs: tuple[list[int], ...]) -> tuple[list[int], ...]:\n    return xs[1:]",
     "def f(xs: tuple[int, ...]) -> tuple[int, ...]:\n    return xs[1:]"),
    ("S403", "@dataclass(eq=False)\nclass Bad(Exception):\n    args: str", "@dataclass(eq=False)\nclass Bad(Exception):\n    text: str"),
    ("S410", "def f(x: list[int] | tuple[int, int]) -> int:\n    match x:\n        case (a, b):\n            return a + b\n"
             "        case _:\n            return 0",
     "def f(x: str | tuple[int, int]) -> int:\n    match x:\n        case (a, b):\n            return a + b\n"
     "        case _:\n            return 0"),
    ("S411", "def f(d: dict[str, int], e: str | list[int]) -> bool:\n    return e in d",
     "def f(d: dict[str, int], e: str | tuple[int, ...]) -> bool:\n    return e in d"),
    ("S115", "def f(d: dict[str, int]) -> bool:\n    return d.values() == d.values()", "def f(d: dict[str, int]) -> bool:\n    return d.keys() == d.keys()"),
    ("S419", "def f(d: dict[str, int], s: frozenset[str]) -> int:\n    return len(s | d.keys())",
     "def f(d: dict[str, int], s: set[str]) -> int:\n    return len(s | d.keys())"),
    ("S411", "def f(d: Mapping[str, int], e: str | list[int]) -> bool:\n    return e in d.keys()",
     "def f(d: Mapping[str, int], e: str | None) -> bool:\n    return e in d.keys()"),
    ("S417", "def app(g: Callable[[int], int]) -> int:\n    return g(0)\ndef inv(x: Annotated[int, Ge(1)]) -> int:\n    return 10 // x\n"
             "def f() -> int:\n    return app(inv)",
     "def app(g: Callable[[int], int]) -> int:\n    return g(0)\ndef inv(x: Annotated[int, Ge(1)]) -> int:\n    return 10 // x\n"
     "def f() -> int:\n    return app(lambda x: inv(abs(x) + 1))"),
    ("S417", "type Pos = Annotated[int, Ge(1)]\ndef inv(x: Pos) -> int:\n    return 10 // x\n"
             "def f(xs: list[int]) -> list[int]:\n    return sorted(xs, key=inv)",
     "type Num = int\ndef inv(x: Num) -> int:\n    return 10 - x\ndef f(xs: list[int]) -> list[int]:\n    return sorted(xs, key=inv)"),
    ("S417", "def half(x: int) -> int:\n    if SPEC:\n        requires(x % 2 == 0)\n    return x // 2\n"
             "def f(xs: list[int]) -> list[int]:\n    return sorted(xs, key=half)",
     "def half(x: int) -> int:\n    if SPEC:\n        ensures(lambda r: r <= abs(x))\n    return x // 2\n"
     "def f(xs: list[int]) -> list[int]:\n    return sorted(xs, key=half)"),
    ("S417", "def f(xs: list[str]) -> list[str]:\n    return sorted(xs, key=int)",
     "def f(xs: list[str]) -> list[str]:\n    return sorted(xs, key=lambda s: int(s))"),
    ("S417", "def f(xs: list[str], order: list[str]) -> list[str]:\n    return sorted(xs, key=order.index)",
     "def f(xs: list[str], order: list[str]) -> list[str]:\n    return sorted(xs, key=order.count)"),
    ("S419", "def f(xs: Mut[list[int]]) -> None:\n    xs *= 2", "def f(xs: Mut[list[int]]) -> None:\n    xs += xs.copy()"),
    ("S425", "def f(d: dict[str, list[int]], k: str) -> int:\n    return len(d.get(k, [1]))",
     "def f(d: dict[str, list[int]], k: str) -> int:\n    row = d.get(k)\n    return len(d.get(k, [])) if row is None else len(row)"),
    ("S414", "@dataclass(frozen=True, slots=True)\nclass P:\n    x: int\n\n    @mutating\n    def f(self) -> None:\n        pass",
     "@dataclass(slots=True)\nclass P:\n    x: int\n\n    @mutating\n    def f(self) -> None:\n        self.x = 0"),
    ("S414", "def f(c: Circle) -> None:\n    c.radius = 1",
     "def f(b: Mut[Box]) -> None:\n    b.best = 1"),
    ("S414", "def f(b: Mut[Box]) -> None:\n    b.worst = 1",
     "def f(b: Mut[Box]) -> None:\n    b.items = [1]"),
    ("S410", "def f(b: Mut[Box]) -> None:\n    b.best = 'a'",
     "def f(b: Mut[Box]) -> None:\n    b.best = None"),
    ("S410", "def f(b: Mut[Box]) -> int:\n    if b.best is None:\n        return 0\n    b.best = None\n    return b.best",
     "def f(b: Mut[Box]) -> int:\n    if b.best is None:\n        return 0\n    b.best = 2\n    return b.best"),
    ("S419", "def f(b: Mut[Box]) -> int:\n    if b.best is None:\n        return 0\n    n = b.put(1)\n    return b.best + n",
     "def f(b: Mut[Box]) -> int:\n    if b.best is None:\n        return 0\n    n = b.size()\n    return b.best + n"),
    ("S415", "def f() -> int:\n    return Box([]).put(1)",
     "def f() -> int:\n    b = Box([])\n    return b.put(1)"),
    ("S416", "def f(b: Mut[Box]) -> int:\n    return b.size() + b.put(1)",
     "def f(bs: Mut[list[Box]]) -> int:\n    return 1 + bs[0].put(1)"),
    ("S424", "@dataclass(slots=True)\nclass P:\n    x: int\n\n    @invariant\n    def ok(self) -> int:\n        return self.x",
     "@dataclass(slots=True)\nclass P:\n    x: int\n\n    @invariant\n    def ok(self) -> bool:\n        return self.x > 0"),
    ("S424", "@dataclass(slots=True)\nclass P:\n    x: int\n\n    @invariant\n    def ok(self, y: int) -> bool:\n        return self.x > y",
     "@dataclass(slots=True)\nclass P:\n    x: int\n\n    @invariant\n    def ok(self) -> bool:\n        return self.x > 0"),
    ("S425", "def f(b: Mut[Box]) -> None:\n    c = replace(b, best=1)\n    b.items = c.items",
     "def f(b: Mut[Box]) -> None:\n    if SPEC:\n        ensures(b == replace(old(b), best=b.best))\n    b.best = 1"),
    ("S424", "@ghost\ndef f(xs: list[list[int]]) -> int:\n    ys = xs[1:]\n    ys[0].append(1)\n    return len(xs[1])",
     "@ghost\ndef f(xs: list[list[int]]) -> int:\n    ys = xs[1:]\n    return len(ys[0])"),
    ("S425", "def f(b: Box) -> Box:\n    return replace(b, best=1)",
     "def f(b: Box) -> Box:\n    return replace(b, items=[1])"),
    ("S407", "@dataclass(frozen=True, slots=True)\nclass P:\n    b: Box",
     "@dataclass(slots=True)\nclass P:\n    b: Box"),
    ("S407", "def f(b: Box) -> int:\n    return len({b})",
     "def f(b: Box) -> int:\n    return len([clone(b)])"),
    ("S407", "def f(xs: list[list[int]]) -> bool:\n    return last(xs) is None",
     "def f(xs: list[tuple[int, ...]]) -> bool:\n    return last(xs) is None"),
    ("S405", "def f(xs: list[int | None]) -> bool:\n    return last(xs) is None",
     "def f(xs: list[int | str]) -> bool:\n    return last(xs) is None"),
    ("S405", "def f() -> bool:\n    return same(1, True)",
     "def f() -> bool:\n    return same(1, 2) and same(True, False)"),
    ("S405", "def f[T](x: T | int) -> int:\n    return 1",
     "def f[T](x: T | None) -> int:\n    return 1"),
    ("S403", "def f[Circle](x: Circle) -> int:\n    return 1",
     "def f[Round](x: Round) -> int:\n    return 1"),
    ("S410", "def f(xs: list[int]) -> str | None:\n    return last(xs)",
     "def f(xs: list[int]) -> int | None:\n    return last(xs)"),
    ("S411", "def f[T](x: T) -> bool:\n    return x == 1",
     "def f[T](x: T, y: T) -> bool:\n    return x == y"),
    ("S412", "def f[T](x: T, y: T) -> bool:\n    return x < y",
     "def f[T](x: T, y: T) -> bool:\n    return x != y"),
    ("C408", "def g[T](n: int) -> list[T]:\n    return []\ndef f() -> int:\n    return len(g(1))",
     "def g[T](x: T) -> list[T]:\n    return []\ndef f() -> int:\n    return len(g(1))"),
    ("U001", "def f[T: int](x: T) -> int:\n    return 1",
     "from collections.abc import Hashable\ndef f[T: Hashable](x: T) -> int:\n    return 1"),
    ("U001", "@dataclass(frozen=True, slots=True)\nclass C:\n    x: int\n\n    def m[T](self, y: T) -> T:\n        return y",
     "@dataclass(frozen=True, slots=True)\nclass C:\n    x: int\n\n    def m(self, y: int) -> int:\n        return y"),
    ("S410", "def f[T](x: T, n: int) -> int:\n    return 0 if n <= 0 else f((x, x), n - 1)",
     "def f[T](x: T, n: int) -> int:\n    return 0 if n <= 0 else f(x, n - 1)"),
    ("S404", "@dataclass(frozen=True, slots=True)\nclass Folder:\n    child: tuple[Folder]",
     "@dataclass(frozen=True, slots=True)\nclass Folder:\n    child: tuple[Folder, ...]"),
    ("S426", "def f(x: int) -> int:\n    return x\n    x.append(1)", "def f(x: int) -> int:\n    x += 1\n    return x"),
    ("S426", "def f() -> int:\n    while True:\n        pass\n    return 1",
     "def f() -> int:\n    while True:\n        break\n    return 1"),
    ("S426", "def f(x: int | str) -> int:\n    if isinstance(x, int):\n        return x\n    elif isinstance(x, str):\n"
             "        return len(x)\n    else:\n        raise ValueError('x')",
     "def f(x: int | str) -> int:\n    if isinstance(x, int):\n        return x\n    elif isinstance(x, str):\n"
     "        return len(x)\n    else:\n        assert_never(x)"),
    ("S426", "def f(x: int) -> int:\n    try:\n        return x // 2\n    except ValueError:\n        x = 0\n    else:\n"
             "        x = 1\n    return x",
     "def f(x: int) -> int:\n    try:\n        x = x // 2\n    except ValueError:\n        x = 0\n    else:\n        x = 1\n    return x"),
    ("S141",
     "class Count:\n    def __init__(self) -> None:\n        self.n = 0\n    @mutating\n    def up(self) -> int:\n        self.n += 1\n        return self.n\n"
     "@implements(Count)\nclass Steps:\n    def __init__(self) -> None:\n        self.twice = 0\n    def _count(self) -> Count:\n        c = Count()\n        c.n = self.twice // 2\n        return c\n",
     "class Count:\n    def __init__(self) -> None:\n        self.n = 0\n    @mutating\n    def up(self) -> int:\n        self.n += 1\n        return self.n\n"
     "@implements(Count)\nclass Steps:\n    def __init__(self) -> None:\n        self.twice = 0\n    def _count(self) -> Count:\n        c = Count()\n        c.n = self.twice // 2\n        return c\n"
     "    @mutating\n    def up(self) -> int:\n        self.twice += 2\n        return self.twice // 2"),
]


@pytest.mark.parametrize("body", [
    "@dataclass(frozen=True, slots=True)\nclass R:\n    x: int",
    "def f(xs: Mut[list[int]]) -> None:\n    xs.append(1)",
    "from sibon import requires\ndef f(x: int) -> int:\n    if SPEC:\n        requires(x > 0)\n    return x",
])
def test_vocabulary_must_be_imported(body: str) -> None:
    found = [d.message for d in check(SourceFile("t.py", f"# sibon: 2027\n{body}\n")) if d.code == "S401"]
    assert len(found) == 1 and "add `from " in found[0], found


@pytest.mark.parametrize(("code", "bad", "good"), PAIRS, ids=[f"{c}-{i}" for i, (c, _, _) in enumerate(PAIRS)])
def test_rule(code: str, bad: str, good: str) -> None:
    assert set(codes(bad)) == {code}
    assert codes(good) == []


def test_every_rule_is_tested() -> None:
    tested = {code for code, _, _ in PAIRS}
    assert sorted(c for c, r in RULES.items() if r.stage == "types" and c not in tested) == []


ACCEPT: list[tuple[str, str]] = [
    ("an empty literal takes its type from its context",
     "def f(xs: tuple[int, ...], b: bool) -> bool:\n    ys = [] if b else list(xs)\n    ys += [1] if b else []\n"
     "    return tuple(ys) == xs + ((1,) if b else ()) or xs == (() if b else (1,))"),
    ("`done` of a text is a text",
     "def f(s: str) -> str:\n    out = \"\"\n    for c in s:\n        if SPEC:\n            invariant(out == done(s))\n"
     "        out += c\n    return out"),
    ("narrowing by early return",
     "def f(s: Square) -> int:\n    if s.label is None:\n        return 0\n    return len(s.label)"),
    ("narrowing through and, or and not",
     "def f(x: int | None, y: str | None) -> bool:\n    if x is None or not (y is not None and len(y) > x):\n        return False\n"
     "    return x > len(y)"),
    ("narrowing in a comprehension condition",
     "def f(xs: list[int | None]) -> list[int]:\n    return [x for x in xs if x is not None]"),
    ("narrowing by isinstance",
     "def f(s: Shape) -> int:\n    return s.radius if isinstance(s, Circle) else s.area()"),
    ("requires narrows the body",
     "def f(x: int | None) -> int:\n    if SPEC:\n        requires(x is not None and x > 0)\n    return x + 1"),
    ("an optional found in a loop",
     "def f(xs: list[int]) -> int:\n    best: int | None = None\n    for x in xs:\n        if best is None or x > best:\n"
     "            best = x\n    return best if best is not None else 0"),
    ("sibling loops bind one name at two types",
     "def f(xs: list[int], ys: list[str]) -> int:\n    n = 0\n    for x in xs:\n        n += x\n    for x in ys:\n"
     "        n += len(x)\n    return n"),
    ("tuples that own lists",
     "def f(xs: list[int]) -> tuple[list[int], list[int]]:\n    small: list[int] = []\n    large: list[int] = []\n"
     "    for x in xs:\n        if x < 10:\n            small.append(x)\n        else:\n            large.append(x)\n"
     "    return small, large"),
    ("views in loops and pairs",
     "def f(d: dict[str, list[int]]) -> int:\n    n = 0\n    for i, (k, v) in enumerate(d.items(), 1):\n"
     "        n += i * len(k) + sum(v)\n    return n"),
    ("dictionary defaults",
     "def f(d: Mut[dict[str, int]], k: str) -> int | None:\n    d[k] = d.get(k, 0) + 1\n    return d.pop(k, None)"),
    ("read-only parameter types",
     "def total(xs: Sequence[int], m: Mapping[str, int]) -> int:\n    return sum(xs) + sum(m.values())\n"
     "def f() -> int:\n    return total([1], {'a': 1}) + total((1, 2), {})"),
    ("functions as arguments",
     "def f(xs: list[str], order: dict[str, int]) -> list[str]:\n    ys = sorted(xs, key=len)\n"
     "    ys.sort(key=lambda s: (len(s), s), reverse=True)\n    return ys"),
    ("swap and unpack",
     "def f(xs: Mut[list[int]], i: int, j: int) -> int:\n    xs[i], xs[j] = xs[j], xs[i]\n    a, b = divmod(i, 2)\n"
     "    a, b = b, a\n    return a + b"),
    ("nested patterns",
     "def f(p: tuple[Shape, bool]) -> int:\n    match p:\n        case (Circle(r), True):\n            return r\n"
     "        case (Circle(), False):\n            return 0\n        case (Square(n, None), _):\n            return n\n"
     "        case (Square(n, str(s)), _):\n            return n + len(s)"),
    ("a loop that only leaves by break",
     "def f(n: int) -> int:\n    while True:\n        if SPEC:\n            decreases(n)\n        if n <= 0:\n"
     "            found = n\n            break\n        n -= 1\n    return found"),
    ("handlers see the state before the body",
     "def f(d: dict[str, int], k: str) -> int:\n    n = 0\n    try:\n        n = d[k]\n        n = checked(n)\n"
     "    except KeyError:\n        n += 1\n    except Refused:\n        return n\n    finally:\n        trace(n)\n    return n"),
    ("displays take their type from the context",
     "def f(n: int) -> list[tuple[int, str | None]]:\n    grid: list[list[int | None]] = [[None] * n for _ in range(n)]\n"
     "    return [(len(grid), None), (1, 'a')] + [(0, None)]"),
    ("repeating a tuple",
     "def f(n: int) -> tuple[int, ...]:\n    flags = n * (True, False)\n    return (0,) * n + (len(flags),)"),
    ("copying a record",
     "def f(s: Square) -> Square:\n    return replace(s, side=s.side + 1)"),
    ("refined parameters",
     "def f(n: Annotated[int, Ge(0)], xs: Annotated[list[int], MinLen(1)]) -> int:\n    return n + xs[0]"),
    ("unions with a list",
     "def f(x: str | list[int] | None, d: dict[str, int], xs: list[str]) -> int:\n    if x is None:\n        return len(xs)\n"
     "    if isinstance(x, list):\n        return sum(x)\n    return d.get(x, 0) + int(x in d) + int(x in xs)"),
    ("specification vocabulary",
     "def f(xs: Mut[list[int]], n: int) -> None:\n    if SPEC:\n        requires(n >= 0)\n"
     "        raises(ValueError, n > 100, then=xs == old(xs))\n"
     "        ensures(implies(n > 0, len(xs) == len(old(xs)) + n))\n    if n > 100:\n        raise ValueError('n')\n"
     "    for i in range(n):\n        if SPEC:\n            invariant(len(xs) == len(old(xs)) + len(done(range(n))))\n"
     "        xs.append(i)"),
    ("invariants about the loop counter",
     "def f(xs: tuple[int, ...]) -> int:\n    k = 0\n    for i in range(len(xs)):\n        if SPEC:\n            invariant(k == i)\n"
     "        k += 1\n    for i, x in enumerate(xs):\n        if SPEC:\n            invariant(k == i + len(xs))\n        k += 1\n    return k"),
]


@pytest.mark.parametrize(("label", "body"), ACCEPT, ids=[label for label, _ in ACCEPT])
def test_accept(label: str, body: str) -> None:
    assert [d.render() for d in check(module(body))] == []


FIXES: list[tuple[str, str, str]] = [
    ("empty list", "def f(xs: list[int]) -> int:\n    if SPEC:\n        requires(xs)\n    return 0", "requires(len(xs) > 0)"),
    ("not", "def f(s: str) -> int:\n    if SPEC:\n        requires(not s)\n    return 0", "requires(not len(s) > 0)"),
    ("loop over a set", "def f(s: set[int]) -> int:\n    for x in s:\n        return x\n    return 0", "for x in sorted(s):"),
    ("number", "def f(n: int) -> int:\n    if SPEC:\n        requires(n % 2)\n    return 0", "requires((n % 2) != 0)"),
    ("optional record", "def f(c: Circle | None) -> int:\n    if SPEC:\n        requires(c)\n    return 0", "requires(c is not None)"),
    ("bool as a number", "def f(a: int, b: int) -> int:\n    return (a > b) - (a < b)", "return (int(a > b)) - (int(a < b))"),
    ("count", "def f(xs: list[int]) -> int:\n    return sum(x > 0 for x in xs)", "return sum(int(x > 0) for x in xs)"),
]


MISSING_IMPORT = "# sibon: 2027\ndef f(x: int) -> int:\n    if SPEC:\n        requires(x > 0)\n    return x\n"


@pytest.mark.parametrize(("body", "line"), [(b, line) for _, b, line in FIXES], ids=[label for label, _, _ in FIXES])
def test_fix(body: str, line: str) -> None:
    fixed, applied = fix_text(module(body))
    assert applied
    assert line in fixed
    assert check(SourceFile("t.py", fixed)) == []


def test_fix_of_a_missing_import() -> None:
    fixed, applied = fix_text(SourceFile("t.py", MISSING_IMPORT))
    assert len(applied) == 2 and fixed.startswith("# sibon: 2027\nfrom sibon import SPEC, requires\n")
    assert check(SourceFile("t.py", fixed)) == []


def test_every_autofix_rule_has_a_test() -> None:
    sources = [*(module(body) for _, body, _ in FIXES), SourceFile("t.py", MISSING_IMPORT)]
    fixed = {d.code for src in sources for d in check(src) if d.fix is not None}
    assert sorted(c for c, r in RULES.items() if r.autofix and r.stage == "types" and c not in fixed) == []


def test_no_fix_when_truthiness_also_tests_for_empty() -> None:
    """`if x:` on `int | None` is false for 0, so `is not None` would change the meaning."""
    (diagnostic,) = check(module("def f(x: int | None) -> int:\n    if x:\n        return 1\n    return 0"))
    assert (diagnostic.code, diagnostic.fix) == ("C413", None)


ASYNC: list[tuple[str, str, str]] = [
    ("S131", "async def f(c: Clock) -> int:\n    x = c.sleep(1)\n    return x", "async def f(c: Clock) -> int:\n    x = await c.sleep(1)\n    return x"),
    ("S131", "async def f(c: Clock) -> None:\n    c.sleep(1)", "async def f(c: Clock) -> None:\n    await c.sleep(1)"),
    ("S131", "async def f(xs: list[int]) -> int:\n    return await last(xs)", "async def f(xs: list[int]) -> int | None:\n    return last(xs)"),
    ("S131", "async def f(xs: list[int]) -> None:\n    await gather(one(1), last(xs))", "async def f() -> None:\n    await gather(one(1), one(2))"),
    ("S404", "class D(Capability, Protocol):\n    def now(self) -> int:\n        return 1",
     "class D(Capability, Protocol):\n    def now(self) -> int:\n        raise NotImplementedError"),
    ("S406", "def f(c: Clock) -> Clock:\n    return c", "def f(c: Clock) -> int:\n    return c.now()"),
    ("S406", "def f(c: Clock | None) -> int:\n    return 0", "def f(c: Clock) -> int:\n    return 0"),
    ("S406", "@dataclass(slots=True)\nclass D:\n    c: Clock", "@dataclass(slots=True)\nclass D:\n    c: int"),
    ("S406", "def f(c: Clock) -> int:\n    d = c\n    return 0", "def f(c: Clock) -> int:\n    d = c.now()\n    return d"),
    ("S406", "def f(c: Clock) -> int:\n    return len([c])", "def f(c: Clock) -> int:\n    t = c.now()\n    return len([t])"),
    ("S406", "def f() -> int:\n    c = Clock()\n    return 0", "def f(c: Clock) -> int:\n    return 0"),
    ("S411", "def f(c: Clock, d: Clock) -> bool:\n    return c == d", "def f(c: Clock, d: Clock) -> bool:\n    t = c.now()\n    return t == 1"),
    ("S414", "def f(c: Clock) -> int:\n    return c.later()", "def f(c: Clock) -> int:\n    return c.now()"),
    ("S416", "def f(c: Clock) -> int:\n    return c.now() - c.now()", "def f(c: Clock) -> int:\n    return 1 + c.now()"),
    ("S417", "def f(xs: list[int]) -> list[int]:\n    return sorted(xs, key=one)", "def f(xs: list[int]) -> list[int]:\n    return sorted(xs, key=abs)"),
    ("S424", "def f(c: Clock) -> int:\n    if SPEC:\n        ensures(lambda r: r == c.now())\n    return c.now()",
     "def f(c: Clock) -> int:\n    if SPEC:\n        ensures(lambda r: r == r)\n    return c.now()"),
    ("S424", "@ghost\nasync def f() -> int:\n    return 1", "@ghost\ndef f() -> int:\n    return 1"),
    ("S427", "class D(Capability, Protocol):\n    def put(self, xs: list[int]) -> None:\n        raise NotImplementedError",
     "class D(Capability, Protocol):\n    def put(self, xs: tuple[int, ...]) -> None:\n        raise NotImplementedError"),
    ("S404", "class D(Capability, Protocol):\n    @mutating\n    def put(self: D) -> int:\n        raise NotImplementedError",
     "class D(Capability, Protocol):\n    @mutating\n    def put(self) -> int:\n        raise NotImplementedError"),
    ("S404", "class D(Capability, Protocol):\n    async def put(*, self: D) -> int:\n        raise NotImplementedError",
     "class D(Capability, Protocol):\n    async def put(self, *, n: int) -> int:\n        raise NotImplementedError"),
    ("U001", "async def ask(g: Callable[[int], int]) -> int:\n    return g(1)\n\nasync def f(xs: list[list[int]]) -> None:\n"
             "    await gather_all(ask(x.count) for x in xs)",
     "async def ask(g: Callable[[int], int], n: int) -> int:\n    return g(n)\n\nasync def f(xs: list[int]) -> None:\n"
     "    await gather_all(ask(lambda i: i + 1, x) for x in xs)"),
    ("U001", "async def ask(g: Callable[[int], int]) -> int:\n    return g(1)\n\nasync def f(xs: list[list[int]]) -> None:\n"
             "    await gather_all(ask(x.count) for x in xs)",
     "async def ask(g: Callable[[int], int], n: int) -> int:\n    return g(n)\n\nasync def f(xs: list[int]) -> None:\n"
     "    await gather_all(ask(lambda x: x + 1, x) for x in xs)"),
    ("U001", "async def f(xs: Mut[list[int]]) -> None:\n    await gather_all(grow(xs, i) for i in range(2))",
     "async def f() -> None:\n    await gather_all(one(i) for i in range(2))"),
]


@pytest.mark.parametrize(("code", "rejected", "accepted"), ASYNC, ids=[f"{c}-{i}" for i, (c, _, _) in enumerate(ASYNC)])
def test_effects(code: str, rejected: str, accepted: str) -> None:
    assert code in codes(rejected)
    assert codes(accepted) == []


NAMED: list[tuple[str, str, str]] = [
    ("S404", 'Key = NewType("Kay", str)', 'Key = NewType("Key", str)'),
    ("U001", 'Row = NewType("Row", tuple[int, ...])', 'Row = NewType("Row", int)'),
    ("S410", "def f(n: int) -> UserId:\n    return n", "def f(n: int) -> UserId:\n    return UserId(n)"),
    ("S410", "def f(a: UserId) -> UserId:\n    return a + 1", "def f(a: UserId) -> int:\n    return a + 1"),
    ("S410", "def f(d: dict[UserId, int], n: int) -> int:\n    return d[n]", "def f(d: dict[UserId, int], n: UserId) -> int:\n    return d[n]"),
    ("S410", "def f(xs: list[UserId]) -> list[int]:\n    return xs.copy()", "def f(xs: list[UserId]) -> list[int]:\n    return [x + 0 for x in xs]"),
    ("S411", "def f(a: UserId, b: OrderId) -> bool:\n    return a == b", "def f(a: UserId, b: int) -> bool:\n    return a == b"),
    ("S405", "def f(a: UserId | OrderId) -> int:\n    return 0", "def f(a: UserId | None) -> int:\n    return 0"),
    ("S404", "def f(a: Annotated[UserId, Ge(0)]) -> int:\n    return 0", "def f(a: Annotated[int, Ge(0)]) -> int:\n    return 0"),
    ("S417", "def f() -> int:\n    g = UserId\n    return 0", "def f() -> int:\n    g = UserId(1)\n    return g"),
    ("S404", 'def f(x: Literal["a", 1]) -> int:\n    return 0', 'def f(x: Literal["a", "b"]) -> int:\n    return 0'),
    ("S404", "def f(x: Literal[1, 1]) -> int:\n    return 0", "def f(x: Literal[1, -1]) -> int:\n    return x"),
    ("S405", 'def f(x: Literal["a"] | Literal["b"]) -> int:\n    return 0', 'def f(x: Literal["a"] | None) -> int:\n    return 0'),
    ("S405", "type A = Literal[1] | str\n\ndef f(x: A | int) -> int:\n    return 0", "type A = Literal[1] | str\n\ndef f(x: A | str) -> int:\n    return 0"),
    ("S404", "type A = A\ntype B = A | int\n\ndef f(x: B) -> int:\n    return 0", "type A = int\ntype B = A | None\n\ndef f(x: B) -> int:\n    return 0"),
    ("S402", 'def f(n: Key) -> int:\n    return n + 0\n\nKey = NewType("Key", Base)\ntype Base = int',
     'def f(n: Key) -> int:\n    return n + 0\n\ntype Base = int\nKey = NewType("Key", Base)'),
    ("S402", "LOW = Kind.LOW\n\nclass Kind(Enum):\n    LOW = 1", "class Kind(Enum):\n    LOW = 1\n\nLOW = Kind.LOW"),
    ("S402", "def f(n: int = LEAST) -> int:\n    return n\n\nLEAST = 1", "def f() -> int:\n    return LEAST\n\nLEAST = 1"),
    ("S402", "@dataclass(slots=True)\nclass A:\n    k: Kind = Kind.LOW\n\nclass Kind(Enum):\n    LOW = 1",
     "class Kind(Enum):\n    LOW = 1\n\n@dataclass(slots=True)\nclass A:\n    k: Kind = Kind.LOW"),
    ("S404", "LEAST = 'a'\n\ndef f(x: Annotated[int, Ge(LEAST)]) -> int:\n    return x", "LEAST = 1\n\ndef f(x: Annotated[int, Ge(-LEAST)]) -> int:\n    return x"),
    ("S404", "def f(x: Annotated[int, Ge(int)]) -> int:\n    return x", "def f(x: Annotated[int, Ge(0)]) -> int:\n    return x"),
    ("S405", "def f(x: int | Annotated[int, Ge(5)]) -> int:\n    return x", "def f(x: None | Annotated[int, Ge(5)]) -> int:\n    return 0"),
]


@pytest.mark.parametrize(("code", "rejected", "accepted"), NAMED, ids=[f"{c}-{i}" for i, (c, _, _) in enumerate(NAMED)])
def test_names_and_literals(code: str, rejected: str, accepted: str) -> None:
    assert code in codes(rejected)
    assert codes(accepted) == []


def test_an_import_comes_before_its_use() -> None:
    src = SourceFile("t.py", '# sibon: 2027\nKey = NewType("Key", int)\nfrom typing import NewType\n')
    assert [d.code for d in check(src)] == ["S402"]


def test_an_undefined_name_is_reported_once() -> None:
    found = check(SourceFile("f.py", "# sibon: 2027\ndef f(xs: list[int]) -> list[int]:\n    return clone(xs)\n"))
    assert [(d.code, d.message) for d in found] == [("S401", "`clone` is not defined; add `from sibon import clone`")]


@pytest.mark.parametrize(("factory", "codes"), [("list", []), ("list[int]", []), ("list[str]", ["S404"]), ("lambda: [1]", ["S404"])])
def test_a_factory_is_a_class_or_the_type_of_the_field(factory: str, codes: list[str]) -> None:
    text = f"""\
# sibon: 2027
from dataclasses import dataclass, field


@dataclass(slots=True)
class A:
    xs: list[int] = field(default_factory={factory})
"""
    assert [d.code for d in check(SourceFile("a.py", text)) if d.code != "S410"] == codes


def test_nested_operands_take_linear_time(monkeypatch: pytest.MonkeyPatch) -> None:
    rounds = 0
    infer = Expressions.infer

    def counted(self: Expressions, expr: ast.expr) -> Ty:
        nonlocal rounds
        rounds += 1
        return infer(self, expr)

    monkeypatch.setattr(Expressions, "infer", counted)
    left = right = "x"
    for _ in range(30):
        left, right = f"({left} or x)", f"(x and {right})"
    assert check(module(f"def f(x: int) -> int:\n    return {left} + {right}")) == []
    assert rounds < 2000


def test_the_targets_of_an_assignment_are_checked_in_order() -> None:
    body = "def f(y: str | None) -> list[int]:\n    x: str | None = 'a'\n    a = [0]\n    x, a[len(x) - 1] = y, 1\n    return a"
    assert codes(body) == ["S410"]


def test_a_value_that_is_always_none() -> None:
    (diagnostic,) = check(module("def f(x: int | None) -> int:\n    if x is not None:\n        return x\n    return x or 0"))
    assert diagnostic.code == "C413" and "always None" in diagnostic.message


def test_annotations_in_quotes() -> None:
    text = """\
# sibon: 2027
from dataclasses import dataclass
from typing import Annotated, Literal as L, Optional
from annotated_types import Ge


@dataclass(frozen=True)
class Node:
    value: "Annotated[int, Ge(0)]"
    kind: L["leaf", "Node"] = "leaf"
    next: Optional["Node"] = None

    def f(self, others: list["Node"], é: 'dict[str, "Node"]', more: "Nod | None") -> "int":
        return "a"
"""
    found = check(SourceFile("node.py", text))
    assert [(d.code, d.span.line, text.splitlines()[d.span.line - 1][d.span.col - 1:d.span.end_col - 1]) for d in found] \
        == [("S401", 13, "Nod"), ("S410", 14, '"a"')]


def test_quotes_put_off_an_annotation() -> None:
    text = "# sibon: 2027\nfrom dataclasses import dataclass\n\n\n@dataclass\nclass A:\n    b: {} | None\n\n\n@dataclass\nclass B:\n    n: int\n"
    assert {d.code for d in check(SourceFile("a.py", text.format("B")))} == ({"S408"} if sys.version_info < (3, 14) else set())
    assert check(SourceFile("a.py", text.replace("{} | None", '"B | None"'))) == []


def _no_rule(self: Expressions, expr: ast.Call) -> Ty:
    return INT


def test_an_argument_that_no_rule_reads_is_reported(monkeypatch: pytest.MonkeyPatch) -> None:
    text = "def f(x: int) -> int:\n    return abs(x // 0)"
    assert codes(text) == []
    monkeypatch.setattr(Expressions, "_call_abs", _no_rule)
    assert codes(text) == ["U001"]
