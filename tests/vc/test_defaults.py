"""`defaultdict`. The correct programs are in `conformance/proofs/defaults.py`."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from __future__ import annotations
from collections import defaultdict

from sibon import SPEC, Mut, ensures, old, raises, requires


def plain(d: dict[str, int], k: str) -> int:
    if SPEC:
        ensures(lambda r: r == d.get(k, -1))
    try:
        return d[k]
    except KeyError:
        return -1


"""
COUNTS = "d: defaultdict[str, int]"


def source(text: str) -> SourceFile:
    return SourceFile("program.py", HEADER + text + "\n")


@pytest.mark.parametrize("code, text", [
    ("S410", f"def f({COUNTS}) -> int:\n    return plain(d, 'a')"),
    ("S410", f"def f({COUNTS}) -> dict[str, int]:\n    return d"),
    ("S410", "def f(d: dict[str, int]) -> defaultdict[str, int]:\n    return d"),
    ("S410", f"def f() -> int:\n    {COUNTS} = {{}}\n    return len(d)"),
    ("S410", f"def f() -> int:\n    {COUNTS} = defaultdict(list)\n    return len(d)"),
    ("S410", f"def f(xs: list[tuple[str, int]]) -> int:\n    {COUNTS} = dict(xs)\n    return len(d)"),
    ("C408", "def f() -> int:\n    d = defaultdict(int)\n    return len(d)"),
    ("S404", "def f(d: defaultdict[str, tuple[int, ...]]) -> int:\n    return len(d)"),
    ("S416", f"def f(d: Mut[defaultdict[str, int]], k: str) -> int:\n    return len(d) + d[k]"),
    ("S416", f"def f(d: Mut[defaultdict[str, int]], k: str) -> bool:\n    return len(k) > 1 and d[k] == 0"),
    ("S416", f"def f(d: Mut[defaultdict[str, int]], k: str) -> None:\n    while d[k] < 3:\n        d[k] += 1"),
    ("S416", f"def f(d: Mut[defaultdict[str, int]], ks: list[str]) -> list[int]:\n    return [d[k] for k in ks]"),
    ("S416", f"def f(d: Mut[defaultdict[str, int]], ks: list[str]) -> list[list[int]]:\n    return [[d[k] for k in ks] for k in d]"),
    ("S416", f"def f(d: Mut[defaultdict[str, int]], k: str) -> None:\n    assert d[k] == 0"),
    ("S501", "def f() -> dict[str, list[int]]:\n    d: defaultdict[str, list[int]] = defaultdict(list)\n    x = dict(d)\n    d['a'].append(1)\n    return x"),
])
def test_reject(code: str, text: str) -> None:
    assert code in {d.code for d in check(source(text))}


def test_a_borrowed_dictionary_cannot_be_read_in_a_way_that_adds_keys() -> None:
    assert check(source(f"def f({COUNTS}, k: str) -> int:\n    return d[k]"))


@pytest.mark.parametrize("text, shown", [
    ("def f(d: Mut[defaultdict[str, int]]) -> None:\n    if SPEC:\n        ensures(len(d) == len(old(d)))\n    if d['a'] > 0:\n        d['a'] = 0",
     "defaultdict(int, {})"),
    ("def f(d: Mut[defaultdict[str, int]], k: str) -> None:\n    if SPEC:\n        ensures(d[k] == 0)\n    d.pop(k, None)", "in the specification"),
    ("def f(k: str) -> int:\n    if SPEC:\n        ensures(lambda r: r == 0)\n    d: defaultdict[str, list[int]] = defaultdict(list)\n"
     "    if len(d[k]) == 0:\n        return len(d)\n    return 0", "returns 1"),
    ("def f(d: Mut[defaultdict[str, int]], k: str) -> int:\n    if SPEC:\n        raises(KeyError, k not in d)\n    return d[k]", "f("),
])
def test_reading_adds_the_key(text: str, shown: str) -> None:
    src = source(text)
    assert check(src) == []
    report = next(r for r in prove(src) if r.function == "f")
    assert report.verdict == "refuted" and shown in str(report)


BAG = """\
@dataclass
class Bag:
    d: defaultdict[int, int]

    @property
    def size(self) -> int:
        if SPEC:
            ensures(lambda r: r == len(self.d))
        return len(self.d)


"""


@pytest.mark.parametrize("code, text", [
    ("S416", "def f(b: Mut[Bag]) -> int:\n    return b.size + b.d[7]"),
    ("S416", "def f(ds: list[defaultdict[str, int]], d: dict[str, int]) -> int:\n    return sum(d[k] for k in d for d in ds)"),
    ("S505", "def f(b: Bag) -> int:\n    return b.d[7]"),
    ("S410", "def f() -> int:\n    d: defaultdict[int, list[int]] = defaultdict(list[1 // 0])\n    return len(d)"),
])
def test_a_missing_key_is_not_added_too_early(code: str, text: str) -> None:
    program = SourceFile("program.py", HEADER.replace("from collections ", "from dataclasses import dataclass\nfrom collections ") + BAG + text + "\n")
    assert code in [d.code for d in check(program)]


def test_a_property_that_gives_the_key_is_read_once() -> None:
    text = """\
def f(b: Mut[Bag]) -> int:
    if SPEC:
        requires(len(b.d) == 0)
        ensures(lambda r: r == 0 and b.d == {0: 0})
    return b.d[b.size]
"""
    program = SourceFile("program.py", HEADER.replace("from collections ", "from dataclasses import dataclass\nfrom collections ") + BAG + text)
    assert check(program) == []
    assert next(r for r in prove(program) if r.function == "f").open == ()
