"""Private functions that return a part of an argument."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove, run_contracts
from sibon.tool.vc.verify import Report

SHELF = """\
# sibon: 2027
from __future__ import annotations

from sibon import SPEC, ensures, mutating, old


class Shelf:
    def __init__(self) -> None:
        self.rows: dict[int, list[int]] = {}

    def _row(self, n: int) -> list[int]:
        return self.rows[n]

    def _some(self, n: int) -> list[int]:
        return self.rows.get(n, [])

    def _last(self, n: int) -> list[int]:
        return self._row(n)

    @mutating
    def add(self, n: int, x: int) -> None:
        if SPEC:
            ensures(self._row(n) == old(self)._some(n) + [x])
        if n not in self.rows:
            self.rows[n] = []
        row = self._row(n)
        row.append(x)

    def size(self, n: int) -> int:
        return len(self._last(n))

"""


def reports(text: str) -> dict[str, Report]:
    src = SourceFile("program.py", text)
    assert [d.render() for d in check(src)] == []
    return {r.function: r for r in prove(src)}


def test_a_call_stands_for_what_the_function_returns() -> None:
    found = reports(SHELF)
    assert found["Shelf.add"].verdict == "proved"
    assert found["Shelf.size"].verdict == "refuted"                     # there may be no such row
    assert found["Shelf._some"].part_of == ("Shelf.add",) and found["Shelf._last"].part_of == ("Shelf.size",)
    assert found["Shelf._row"].part_of == ("Shelf._last", "Shelf.add")


@pytest.mark.parametrize("use", [
    "    def row(self, n: int) -> list[int]:\n        return self._row(n)\n",
    "    def other(self, shelves: list[Shelf]) -> int:\n        return len(shelves[0]._row(0))\n",
    "    def most(self) -> int:\n        return max(self.rows, key=self._row)\n",
    "    def first(self, ns: list[int]) -> int:\n        return len(self._row(ns[0]))\n",
])
def test_a_part_does_not_leave_its_object(use: str) -> None:
    assert check(SourceFile("program.py", SHELF + use)) != []


def test_the_class_of_a_parameter_tells_which_lookup_it_is() -> None:
    other = """
    def same(self, shelf: Shelf, box: Box, n: int) -> bool:
        return n in self.rows and n in shelf.rows and self._row(n) == shelf._row(n) and box.longest(n) == 3


class Box:
    def __init__(self, n: int) -> None:
        self.pages = [[n], [n, n]]

    def _row(self, n: int) -> list[int]:
        return self.pages[n]

    def longest(self, n: int) -> int:
        return len(self._row(0)) + len(self._row(1))


def both(shelf: Shelf, box: Box, n: int) -> int:
    return len(shelf._some(n)) + box.longest(n)
"""
    found = reports(SHELF + other.lstrip("\n"))
    assert found["Shelf.same"].verdict == "proved" and "Shelf.same" in found["Shelf._row"].part_of
    assert found["Box._row"].part_of == ("Box.longest",) and found["Shelf._some"].part_of == ("both", "Shelf.add")


def test_a_part_can_be_read_in_a_lambda() -> None:
    found = reports(SHELF + "    def widest(self) -> int | None:\n        return max(self.rows, key=lambda n: len(self._row(n)), default=None)\n")
    assert found["Shelf.widest"].verdict == "proved" and "Shelf.widest" in found["Shelf._row"].part_of


def test_a_public_function_cannot_return_a_part() -> None:
    text = "# sibon: 2027\n\n\ndef row(grid: list[list[int]]) -> list[int]:\n    return grid[0]\n\n\ndef f(grid: list[list[int]]) -> int:\n    return len(row(grid))\n"
    assert [d.code for d in check(SourceFile("program.py", text))] == ["S506"]
    private = text.replace("row(", "_row(")
    assert check(SourceFile("program.py", private)) == [] and reports(private)["_row"].part_of == ("f",)


NAMED = """\
# sibon: 2027
from collections import deque


def _row(rows: dict[int, deque[int]], n: int) -> deque[int]:
    return rows.get(n, deque())


def size(rows: dict[int, deque[int]], {0}: int) -> int:
    return len(_row(rows, {0}))
"""


def test_names_mean_the_same_in_the_caller() -> None:
    assert check(SourceFile("program.py", NAMED.format("n"))) == []
    assert [d.code for d in check(SourceFile("program.py", NAMED.format("deque")))] == ["S506"]


FAMILY = """\
# sibon: 2027
from dataclasses import dataclass

from sibon import SPEC, ensures, requires


@dataclass
class Base:
    rows: dict[int, list[int]]
    other: dict[int, list[int]]

    def _row(self, n: int) -> list[int]:
        return self.rows[n]


@dataclass
class First(Base):
    def size(self, n: int) -> int:
        if SPEC:
            requires(n in self.rows)
            ensures(lambda r: r == len(self.rows[n]))
        return len(self._row(n))


@dataclass
class Second(First):
    def _row(self, n: int) -> list[int]:
        return self.other[n]
"""


def test_every_class_has_its_own_lookup() -> None:
    found = reports(FAMILY)
    assert found["First.size"].verdict == "proved" and found["Second.size"].verdict == "refuted"
    assert found["First._row"].part_of == ("First.size",) and found["Second._row"].part_of == ("Second.size",)


def test_a_lookup_runs_as_a_part_of_its_callers() -> None:
    outcomes = run_contracts(SourceFile("program.py", SHELF))
    assert outcomes["Shelf._row"].runs == 0 and outcomes["Shelf._row"].reason == "runs as a part of Shelf._last, Shelf.add"
    assert outcomes["Shelf.size"].failures and not outcomes["Shelf.add"].failures
