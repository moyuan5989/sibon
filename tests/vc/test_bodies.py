"""What callers know from the body of a function that changes something and whose contract does not say what."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

START = """# sibon: 2027
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge

from sibon import SPEC, Mut, clone, ensures, invariant, mutating, old, raises, requires, trusted


class Full(Exception):
    pass


@dataclass
class Row:
    n: int
    xs: list[int]


@dataclass
class Other:
    n: int


"""


def verdicts(text: str) -> dict[str, str]:
    src = SourceFile("m.py", START + text)
    assert [d.render() for d in check(src)] == []
    return {r.function: r.verdict for r in prove(src)}


# Each has functions `g` and `f`. The assertion is what a caller can know, and no assertion holds that says False instead.
BODIES = {
    "one way": ("def g(r: Mut[Row]) -> int:\n    r.n += 1\n    r.xs.append(r.n)\n    return r.n * 2\n",
                "def f(r: Mut[Row]) -> None:\n    n = r.n\n    x = g(r)\n    assert {r.n == n + 1 and x == 2 * n + 2 and r.xs[-1] == r.n}\n"),
    "several ways": ("def g(r: Mut[Row], k: int) -> str:\n    if k == 0:\n        return 'zero'\n    if k > 0:\n        r.n = k\n    else:\n        r.n = -k\n    return 'other'\n",
                     "def f(r: Mut[Row], k: int) -> None:\n    n = r.n\n    x = g(r, k)\n    assert {r.n == (n if k == 0 else abs(k)) and (x == 'zero') == (k == 0)}\n"),
    "an exception": ("def g(r: Mut[Row], k: int) -> None:\n    if k in r.xs:\n        raise Full()\n    r.xs.append(k)\n",
                     "def f(r: Mut[Row], k: int) -> None:\n    n, there = len(r.xs), k in r.xs\n    try:\n        g(r, k)\n    except Full:\n        n -= 1\n        assert {there}\n"
                     "    assert {len(r.xs) == n + 1}\n"),
    "conditions that overlap": ("def g(r: Mut[Row], k: int) -> None:\n    if SPEC:\n        raises(KeyError, k > 0)\n        raises(ValueError, k > 1)\n    if k > 5:\n        raise KeyError('k')\n"
                                "    if k > 1:\n        raise ValueError('k')\n    if k > 0:\n        raise KeyError('k')\n    r.n = k\n",
                                "def f(r: Mut[Row], k: int) -> int:\n    x = 0\n    try:\n        g(r, k)\n    except KeyError:\n        x = 1\n        assert {k > 0}\n    except ValueError:\n        x = 2\n        assert {k > 1}\n"
                                "    assert {x != 0 or r.n == k}\n    return x\n"),
    "what a clause says about the change": ("def g(r: Mut[Row], k: int) -> None:\n    if SPEC:\n        raises(Full, then=True)\n    r.n += 1\n    if k < 0:\n        raise Full()\n",
                                            "def f(r: Mut[Row], k: int) -> None:\n    n = r.n\n    try:\n        g(r, k)\n    except Full:\n        assert {k < 0 and r.n == n + 1}\n    assert {r.n == n + 1}\n"),
    "a handler inside": ("def h(r: Mut[Row], k: int) -> None:\n    if k < 0:\n        raise Full()\n    r.n = k\n\n\ndef g(r: Mut[Row], k: int) -> bool:\n    try:\n        h(r, k)\n    except Full:\n        r.n = 0\n"
                         "        return False\n    return True\n",
                         "def f(r: Mut[Row], k: int) -> None:\n    x = g(r, k)\n    assert {x == (k >= 0) and r.n == max(k, 0)}\n"),
    "finally": ("def g(r: Mut[Row], k: int) -> None:\n    try:\n        if k < 0:\n            raise Full()\n        r.n = 1\n    except Full:\n        r.n = 2\n    finally:\n        r.xs = []\n",
                "def f(r: Mut[Row], k: int) -> None:\n    g(r, k)\n    assert {r.n == (2 if k < 0 else 1) and r.xs == []}\n"),
    "an element": ("def g(r: Mut[Row]) -> None:\n    r.n = 7\n", "def f(rs: Mut[list[Row]]) -> None:\n    if len(rs) > 1:\n        m = rs[1].n\n        g(rs[0])\n        assert {rs[0].n == 7 and rs[1].n == m}\n"),
    "a union": ("def g(r: Mut[Row | Other]) -> None:\n    if isinstance(r, Row):\n        r.xs = [1]\n    else:\n        r.n = 3\n",
                "def f(r: Mut[Row | Other]) -> None:\n    g(r)\n    assert {(r.xs == [1] if isinstance(r, Row) else r.n == 3)}\n"),
    "a type parameter": ("def g[T](xs: Mut[list[T]], x: T) -> int:\n    xs.append(x)\n    return len(xs)\n", "def f(xs: Mut[list[str]]) -> None:\n    n = len(xs)\n    k = g(xs, 'a')\n    assert {k == n + 1 and xs[-1] == 'a'}\n"),
    "a trusted function": ("@trusted\ndef h(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r > n)\n    return n + 1\n\n\ndef g(r: Mut[Row]) -> None:\n    r.n = h(r.n)\n",
                           "def f(r: Mut[Row]) -> None:\n    n = r.n\n    g(r)\n    assert {r.n > n}\n"),
}


@pytest.mark.parametrize("name", BODIES)
def test_callers_know_what_a_body_does(name: str) -> None:
    g, f = BODIES[name]
    assert "{" in f
    right = f.replace("{", "").replace("}", "")
    assert verdicts(f"{g}\n\n{right}")["f"] == "proved"


@pytest.mark.parametrize("name", BODIES)
def test_nothing_contradicts_itself(name: str) -> None:
    g, f = BODIES[name]
    parts = f.split("{")
    for i in range(1, len(parts)):
        wrong = [p if j == 0 else p.partition("}")[2] if j != i else "0 == 1" + p.partition("}")[2] for j, p in enumerate(parts)]
        text = "".join(p if j in (0, i) else f"True{p}" for j, p in enumerate(wrong))
        assert verdicts(f"{g}\n\n{text}")["f"] != "proved", text


@pytest.mark.parametrize(("text", "verdict"), [
    # a contract does not hide what the body does
    ("def g(r: Mut[Row]) -> None:\n    if SPEC:\n        ensures(r.n > 0)\n    r.n = 1\n\n\ndef f(r: Mut[Row]) -> None:\n    g(r)\n    assert r.n == 1\n", "proved"),
    # the arguments have to be allowed
    ("def g(r: Mut[Row], k: int) -> None:\n    if SPEC:\n        requires(k > 0)\n    r.n = 10 // k\n\n\ndef f(r: Mut[Row], k: int) -> None:\n    g(r, k)\n", "refuted"),
    # a call that never ends says nothing wrong
    ("def g(r: Mut[Row], k: int) -> None:\n    r.n = k\n    if k > 0:\n        g(r, k - 1)\n\n\ndef f(r: Mut[Row]) -> None:\n    g(r, 3)\n    assert r.n == 3\n", "refuted"),
    # what a method leaves broken is not known to hold
    ("def g(r: Mut[Row]) -> None:\n    for i in range(3):\n        r.n += 1\n\n\ndef f(r: Mut[Row]) -> None:\n    n = r.n\n    g(r)\n    assert r.n == n + 3\n", "unproved"),
])
def test_what_callers_do_not_know(text: str, verdict: str) -> None:
    assert verdicts(text)["f"] == verdict


def test_objects_with_invariants() -> None:
    found = verdicts("""
class Stock:
    def __init__(self) -> None:
        self.free: Annotated[int, Ge(0)] = 0
        self.held: dict[str, int] = {}

    @invariant
    def positive(self) -> bool:
        return all(n > 0 for n in self.held.values())

    @mutating
    def receive(self, n: int) -> None:
        if n <= 0:
            raise ValueError("n")
        self.free += n

    @mutating
    def reserve(self, order: str, n: int) -> None:
        if n <= 0 or order in self.held or n > self.free:
            raise ValueError("order")
        self._take(order, n)

    @mutating
    def _take(self, order: str, n: int) -> None:
        if SPEC:
            requires(0 < n <= self.free)
        self.free -= n
        self.held[order] = n

    @mutating
    def cancel(self, order: str) -> None:
        if order not in self.held:
            raise KeyError(order)
        self.free += self.held.pop(order)


def undone(stock: Mut[Stock], order: str, n: int) -> None:
    before = clone(stock)
    stock.reserve(order, n)
    assert stock.free == before.free - n
    stock.cancel(order)
    assert stock.free == before.free and stock.held == before.held


def twice(stock: Mut[Stock], order: str, n: int) -> None:
    stock.reserve(order, n)
    try:
        stock.reserve(order, 1)
        assert False
    except ValueError:
        pass


def wrong(stock: Mut[Stock], order: str, n: int) -> None:
    stock.reserve(order, n)
    assert stock.free > 0
""")
    assert found.pop("wrong") == "refuted" and {*found.values()} == {"proved"}


def test_a_caller_knows_the_fields_of_an_exception_that_a_helper_raises() -> None:
    found = verdicts("""
@dataclass(eq=False)
class Late(Exception):
    at: int
    text: str = ""


def check(at: int) -> None:
    if at < 0:
        raise Late(at, text="old")
    if at > 100:
        raise Late(100)


def right(at: int) -> int:
    if SPEC:
        raises(Late, at < 0 or at > 100, then=lambda e: e.at == (at if at < 0 else 100) and (e.text == "old") == (at < 0))
    check(at)
    return at


def wrong(at: int) -> int:
    if SPEC:
        raises(Late, at < 0 or at > 100, then=lambda e: e.at == at)
    check(at)
    return at


def handled(at: int) -> int:
    try:
        check(at)
    except Late as late:
        assert late.at < 0 or late.at == 100
        return late.at
    return at
""")
    assert found.pop("wrong") == "refuted" and {*found.values()} == {"proved"}
