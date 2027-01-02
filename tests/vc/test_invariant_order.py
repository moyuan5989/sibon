"""An invariant of a class can rely on the ones above it, and on no others."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from dataclasses import dataclass

from sibon import SPEC, invariant, mutating


@dataclass
class Grid:
    step: int
    marks: dict[int, int]

"""
POSITIVE = """
    @invariant
    def positive(self) -> bool:
        return self.step > 0
"""
ALIGNED = """
    @invariant
    def aligned(self) -> bool:
        return all(k % self.step == 0 for k in self.marks)
"""
MARK = """
    @mutating
    def mark(self, at: int, value: int) -> None:
        self.marks[at // self.step * self.step] = value
"""


def verdicts(text: str) -> dict[str, str]:
    src = SourceFile("program.py", HEADER + text)
    assert not check(src)
    return {r.function: r.verdict for r in prove(src)}


def failure(text: str, name: str) -> str:
    """What a run shows for the first open goal of a function."""
    src = SourceFile("program.py", HEADER + text)
    assert not check(src)
    [report] = [r for r in prove(src) if r.function == name]
    assert report.verdict == "refuted" and report.open[0].example is not None
    return report.open[0].example.what


def test_the_ones_above() -> None:
    assert set(verdicts(POSITIVE + ALIGNED + MARK).values()) == {"proved"}


def test_the_ones_below() -> None:
    assert "ZeroDivisionError" in failure(ALIGNED + POSITIVE, "Grid.aligned")


def test_inherited_ones_are_above() -> None:
    text = POSITIVE + "\n\n@dataclass\nclass Fine(Grid):\n    parts: int\n" + ALIGNED
    assert set(verdicts(text).values()) == {"proved"}


@pytest.mark.parametrize("first, second", [
    ("self.second()", "len(self.marks) % self.step == 0"),
    ("self.step != 0 and self.second()", "len(self.marks) % self.step == 0"),
    ("self.second()", "len(self.marks) % self.step == 0 or self.first()"),
])
def test_no_circle(first: str, second: str) -> None:
    """An invariant that calls one below it would be used to prove itself."""
    found = verdicts(f"""
    @invariant
    def first(self) -> bool:
        return {first}

    @invariant
    def second(self) -> bool:
        return {second}
""")
    assert found["Grid.first"] != "proved"


def test_a_call_needs_the_ones_above() -> None:
    change = """
    @mutating
    def change(self) -> None:
        self.step = 0
        if SPEC:
            assert self.aligned() or not self.aligned()
        self.step = 1
        self.marks = {}
"""
    assert "while Grid.positive is false" in failure(POSITIVE + ALIGNED + change, "Grid.change")


def test_a_change_keeps_all() -> None:
    wider = """
    @mutating
    def wider(self) -> None:
        self.step += 1
"""
    assert "leaves self" in failure(POSITIVE + ALIGNED + wider, "Grid.wider")
