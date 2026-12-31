"""In a sorted list only the neighbours of a place matter: for the order, and for what may not overlap."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.vc.verify import Report

TRACK = '''\
# sibon: 2027
from bisect import bisect_left

from sibon import implements, invariant, mutating


class Track:
    def __init__(self) -> None:
        self.parts: dict[str, tuple[int, int]] = {}

    @mutating
    def put(self, name: str, start: int, end: int) -> None:
        if start >= end or name in self.parts:
            raise ValueError(name)
        if any(start < b and a < end for a, b in self.parts.values()):
            raise RuntimeError(name)
        self.parts[name] = start, end

    @mutating
    def cut(self, name: str) -> None:
        del self.parts[name]

    def names(self) -> list[str]:
        return [name for _, _, name in sorted([(a, b, name) for name, (a, b) in self.parts.items()])]


@implements(Track)
class SortedTrack:
    def __init__(self) -> None:
        self.parts: dict[str, tuple[int, int]] = {}
        self.rows: list[tuple[int, int, str]] = []

    @invariant
    def listed(self) -> bool:
        return self.rows == sorted([(a, b, name) for name, (a, b) in self.parts.items()])

    @invariant
    def apart(self) -> bool:
        return all(self.rows[i][1] <= self.rows[j][0] for j in range(len(self.rows)) for i in range(j))

    @invariant
    def lasting(self) -> bool:
        return all(a < b for a, b in self.parts.values())

    def _track(self) -> Track:
        track = Track()
        track.parts = self.parts.copy()
        return track

    @mutating
    def put(self, name: str, start: int, end: int) -> None:
        if start >= end or name in self.parts:
            raise ValueError(name)
        i = bisect_left(self.rows, (start,))
        if i > 0 and self.rows[i - 1][1] > start or i < len(self.rows) and self.rows[i][0] < end:
            raise RuntimeError(name)
        self.rows.insert(i, (start, end, name))
        self.parts[name] = start, end

    @mutating
    def cut(self, name: str) -> None:
        start, end = self.parts.pop(name)
        self.rows.pop(bisect_left(self.rows, (start, end, name)))

    def names(self) -> list[str]:
        return [name for _, _, name in self.rows]
'''


def reports(program: str) -> dict[str, Report]:
    src = SourceFile("program.py", program)
    assert not check(src)
    return {r.function: r for r in prove(src)}


def test_two_neighbours_are_enough() -> None:
    assert {n: r.verdict for n, r in reports(TRACK).items() if r.verdict != "proved"} == {}


@pytest.mark.parametrize(("old", "new", "method"), [
    ("self.rows[i - 1][1] > start", "self.rows[i - 1][1] >= start", "put"),
    ("self.rows[i - 1][1] > start", "self.rows[i - 1][0] > start", "put"),
    ("if i > 0 and", "if i > 1 and", "put"),
    ("self.rows[i][0] < end", "self.rows[i][0] <= end", "put"),
    ("self.rows.insert(i, ", "self.rows.insert(0, ", "put"),
    ("(self.rows, (start, end, name))", "(self.rows, (start,)) - 1", "cut"),
    ("return [name for _, _, name in self.rows]", "return [name for name in self.parts]", "names"),
])
def test_what_is_wrong_is_refuted_by_calls(old: str, new: str, method: str) -> None:
    assert TRACK.count(old) == 1
    found = reports(TRACK.replace(old, new))
    assert {n for n, r in found.items() if r.verdict != "proved"} == {f"SortedTrack.{method}"}
    report = found[f"SortedTrack.{method}"]
    assert report.verdict == "refuted" and any(o.example is not None and o.example.reached for o in report.open)


@pytest.mark.parametrize(("place", "condition", "verdict"), [
    ("i", "all(row <= new for row in rows[:i]) and all(new <= row for row in rows[i:])", "proved"),
    ("i", "all(row <= new for row in rows[:i])", "refuted"),
    ("0", "all(new <= row for row in rows)", "proved"),
])
def test_a_new_element_in_its_place(place: str, condition: str, verdict: str) -> None:
    found = reports(f'''\
# sibon: 2027
from sibon import SPEC, Mut, ensures, old, requires


def insert(rows: Mut[list[tuple[int, str]]], new: tuple[int, str], i: int) -> None:
    if SPEC:
        requires(rows == sorted(rows) and 0 <= i <= len(rows) and {condition})
        ensures(rows == sorted(old(rows) + [new]))
    rows.insert({place}, new)
''')
    assert found["insert"].verdict == verdict
