"""What a call leaves alone, without a clause that says so."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, effects, prove

START = """\
# sibon: 2027
from __future__ import annotations
from dataclasses import dataclass, field
from sibon import SPEC, Mut, ensures, mutating, old, raises, requires


class Full(Exception):
    pass


@dataclass
class Row:
    n: int = 0
    m: int = 0


@dataclass
class Box:
    items: list[int] = field(default_factory=list[int])
    rows: list[Row] = field(default_factory=list[Row])
    row: Row = field(default_factory=Row)
    n: int = 0

"""


def verdicts(text: str) -> dict[str, str]:
    src = SourceFile("program.py", START + text)
    assert [d.render() for d in check(src)] == []
    return {r.function: r.verdict for r in prove(src)}


def method(body: str, contract: str = "") -> str:
    said = f"        if SPEC:\n            {contract}\n" if contract else ""
    return f"    @mutating\n    def f(self, k: int) -> None:\n{said}" + "".join(f"        {line}\n" for line in body.split("\n"))


KEEPS_N = "\ndef caller(b: Mut[Box]) -> None:\n    n = b.n\n    b.f(1)\n    assert b.n == n\n"
KEEPS_FIRST = "\ndef caller(b: Mut[Box]) -> None:\n    n = b.row.n\n    b.f(1)\n    assert b.row.n == n\n"


@pytest.mark.parametrize("body", [
    "self.items.append(k)",
    "for i in range(3):\n    self.items.append(i)",
    "for i in range(len(self.rows)):\n    self.rows[i].n = k",
    "self.row.n = k",
    "self.g(k)",
    "change(self)",
    "if k > 0:\n    self.f(k - 1)\nself.items.append(k)",
    "self.items, self.rows = [], []",
    "try:\n    raise Full\nexcept Full:\n    self.items.clear()",
])
def test_callers_know_the_fields_that_a_function_does_not_change(body: str) -> None:
    text = method(body) + "    @mutating\n    def g(self, k: int) -> None:\n        self.row = Row(k)\n" + KEEPS_N \
        + "\ndef change(b: Mut[Box]) -> None:\n    b.items = []\n"
    assert set(verdicts(text).values()) == {"proved"}


@pytest.mark.parametrize("body", [
    "self.n = k",
    "self.n += 1",
    "for i in range(3):\n    self.n = i",
    "while self.n < k:\n    self.n += 1",
    "self.g(k)",
    "change(self)",
    "if k > 0:\n    self.h(k - 1)",
    "self.n, self.items = k, []",
    "match k:\n    case 0:\n        pass\n    case _:\n        self.n = 5",
    "try:\n    raise Full\nexcept Full:\n    self.n = k",
    "try:\n    self.items = []\nfinally:\n    self.n = k",
])
def test_callers_do_not_know_the_others(body: str) -> None:
    text = method(body) + "    @mutating\n    def g(self, k: int) -> None:\n        self.n = k\n" \
        + "    @mutating\n    def h(self, k: int) -> None:\n        if k > 0:\n            self.f(k)\n        self.n = k\n" + KEEPS_N \
        + "\ndef change(b: Mut[Box]) -> None:\n    b.n = 3\n"
    assert verdicts(text)["caller"] in ("unproved", "refuted")


@pytest.mark.parametrize("body", ["self.row.n = k", "bump(self.row)", "self.row = Row(k)"])
def test_a_part_of_a_field_is_a_change_of_the_field(body: str) -> None:
    assert verdicts(method(body) + KEEPS_FIRST + "\ndef bump(r: Mut[Row]) -> None:\n    r.n += 1\n")["caller"] in ("unproved", "refuted")


def test_every_override_counts() -> None:
    text = """
@dataclass
class Base:
    n: int = 0
    m: int = 0
    @mutating
    def f(self) -> None:
        self.m += 1

@dataclass
class Other(Base):
    @mutating
    def f(self) -> None:
        self.n += 1

def caller(b: Mut[Base]) -> None:
    n = b.n
    b.f()
    assert b.n == n

def own(b: Mut[Other]) -> None:
    m = b.m
    b.f()
    assert b.m == m
"""
    found = verdicts(text)
    assert found["caller"] in ("unproved", "refuted") and found["own"] == "proved"


def test_a_parameter_of_a_union_type_can_be_the_object() -> None:
    text = """
@dataclass
class Other:
    n: int = 0

def one(u: Mut[Row | Other]) -> None:
    if SPEC:
        ensures(u.n == 1)
    u.n = 1

def f(r: Mut[Row]) -> None:
    if SPEC:
        ensures(r.n == 1)
    for _ in range(2):
        one(r)
    one(r)
"""
    assert set(verdicts(text).values()) == {"proved"}


def test_a_loop_keeps_the_fields_that_it_does_not_change() -> None:
    text = """
def f(b: Mut[Box], xs: list[int]) -> None:
    if SPEC:
        ensures(b.n == old(b.n) and b.row.n == old(b.row.n))
    for x in xs:
        b.items.append(x)
        for r in range(len(b.rows)):
            b.rows[r].m = x

def g(b: Mut[Box], xs: list[int]) -> None:
    if SPEC:
        ensures(b.n == old(b.n))
    for x in xs:
        b.items.append(x)
        for _ in range(x):
            b.n = x
"""
    found = verdicts(text)
    assert found["f"] == "proved" and found["g"] == "refuted"


@pytest.mark.parametrize(("contract", "body", "verdict"), [
    ("raises(Full, k > 3)", "if k > 3:\n    raise Full\nself.n = k", "proved"),
    ("raises(Full, k > 3)", "self.n = k\nif k > 3:\n    raise Full", "refuted"),
    ("raises(Full)", "self.items.append(k)\nif k > 3:\n    raise Full", "refuted"),
    ("raises(Full)", "self.rows.append(Row())\nself.rows[0].n = k\nif k > 3:\n    raise Full", "refuted"),
    ("raises(Full)", "self.items.append(k)\nif k > 3:\n    self.items.pop()\n    raise Full", "proved"),
    ("raises(Full, then=True)", "self.items.append(k)\nif k > 3:\n    raise Full", "proved"),
    ("raises(Full, k > 3, then=self.n == old(self.n) + 1)", "if k > 3:\n    self.n += 1\n    raise Full", "proved"),
    ("raises(Full, k > 3, then=self.n == old(self.n) + 1)", "if k > 3:\n    raise Full", "refuted"),
])
def test_an_exception_leaves_everything_as_it_was(contract: str, body: str, verdict: str) -> None:
    assert verdicts(method(body, contract))["Box.f"] == verdict


@pytest.mark.parametrize(("then", "verdict"), [("", "proved"), (", then=True", "refuted"), (", then=self.n > 0", "refuted")])
def test_what_a_handler_knows(then: str, verdict: str) -> None:
    body = "self.n = 7\nif k > 0:\n    raise Full" if then else "if k > 0:\n    raise Full\nself.n = 7"
    text = method(body, f"raises(Full{then})") + "\ndef caller(b: Mut[Box]) -> None:\n    n, items = b.n, len(b.items)\n    try:\n        b.f(1)\n" \
        "    except Full:\n        assert len(b.items) == items\n        assert b.n == n\n"
    found = verdicts(text)
    assert found["Box.f"] == "proved" and (found["caller"] == "proved") == (verdict == "proved")


def test_a_dictionary_has_an_order_too() -> None:
    text = """
def f(d: Mut[dict[int, int]], k: int) -> None:
    if SPEC:
        requires(k in d)
        raises(Full)
    n = d.pop(k)
    d[k] = n
    raise Full
"""
    assert verdicts(text)["f"] == "refuted"


def test_what_the_outline_says() -> None:
    text = method("self.items.append(k)\nself.row.n = k") + "    @mutating\n    def nothing(self) -> None:\n        pass\n" \
        + "    @mutating\n    def all(self) -> None:\n        self.items, self.rows, self.row, self.n = [], [], Row(), 0\n"
    said = effects(SourceFile("program.py", START + text))
    assert [*said.values()] == ["changes only self.items, self.row", "changes nothing"]


STORE = """\
def bump(row: Mut[Row]) -> None:
    row.n -= 1


def drop(d: Mut[dict[str, int]]) -> None:
    d["a"] = -1


class Store:
    def __init__(self) -> None:
        self.row = Row()
        self.sizes: dict[str, int] = {}
        self.last = 0

    @invariant
    def valid_row(self) -> bool:
        return self.row.n >= 0

    @invariant
    def valid_sizes(self) -> bool:
        return all(n >= 0 for n in self.sizes.values())

    @mutating
    def change(self, k: str, n: int) -> None:
"""


@pytest.mark.parametrize(("body", "proved"), [
    ("self.last = n", True), ("self.row.m = n", True), ("self.sizes[k] = 3", True), ("for i in range(n):\n            self.last += i", True),
    ("self.row.n = n", False), ("bump(self.row)", False), ("self.sizes[k] = n", False), ("drop(self.sizes)", False),
    ("for i in range(n):\n            self.sizes[k] = -i\n            self.last += 1", False),
])
def test_invariants_about_fields_that_change(body: str, proved: bool) -> None:
    text = f"{STORE}        {body}\n"
    src = SourceFile("program.py", START.replace("import SPEC, Mut, ensures", "import SPEC, Mut, ensures, invariant") + text)
    assert [d.render() for d in check(src)] == []
    report = next(r for r in prove(src) if r.function == "Store.change")
    assert (report.verdict == "proved") == proved
    assert proved or {o.goal.kind for o in report.open} == {"class invariant"}
