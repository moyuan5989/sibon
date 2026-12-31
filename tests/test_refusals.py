"""Errors that Python raises by itself in the methods of a model say which calls the model refuses."""
import ast
import random
from collections import deque
from typing import Any

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, effects, prove
from sibon.tool.surface.agree import make_refusals_explicit
from sibon.tool.surface.blocks import parse_program
from sibon.tool.vc.verify import Report

STATE = '''\
from __future__ import annotations
from collections import deque
from heapq import heappop


class Row:
    day: int
    names: list[str]


class Box:
    size: int

    def get(self, k: int) -> int:
        return 10 // (k - self.size)


class State:
    marks: dict[str, int]
    days: list[int]
    line: deque[int]
    fixed: tuple[int, str]
    open: set[int]
    lists: dict[str, list[int]]
    rows: list[Row]
    box: Box

    def add(self, name: str, k: int, i: int) -> object:
'''


def methods(body: str) -> tuple[Any, Any, str]:
    """The method in a class of its own, as it is and with its errors as `raise` statements, and the text of the latter."""
    program = STATE + "".join(f"        {line}\n" for line in body.split("\n"))
    plain = ast.parse(program)
    explicit, _ = parse_program(SourceFile("state.py", program))
    make_refusals_explicit(explicit, "State", "add")
    found: list[dict[str, Any]] = []
    for tree in plain, explicit:
        space: dict[str, Any] = {}
        exec(compile(tree, "state.py", "exec"), space)
        found.append(space)
    return found[0], found[1], ast.unparse(explicit)


def outcome(space: Any, seed: int) -> tuple[object, ...]:
    rng = random.Random(seed)
    row, state = space["Row"](), space["State"]()
    names = ["a", "b", "c"]
    row.day, row.names = rng.randrange(-1, 3), rng.sample(names, rng.randrange(3))
    state.marks = {n: rng.randrange(-3, 4) for n in rng.sample(names, rng.randrange(4))}
    state.days = [rng.randrange(3) for _ in range(rng.randrange(4))]
    state.line = deque(rng.randrange(3) for _ in range(rng.randrange(3)))
    state.fixed, state.open = (rng.randrange(3), rng.choice(names)), set(rng.sample(range(3), rng.randrange(3)))
    state.lists = {n: [rng.randrange(3) for _ in range(rng.randrange(3))] for n in rng.sample(names, rng.randrange(4))}
    state.rows = [row] * rng.randrange(3)
    state.box = space["Box"]()
    state.box.size = rng.randrange(3)
    args = rng.choice(names), rng.randrange(3), rng.randrange(-4, 5)
    try:
        result: object = state.add(*args)
    except Exception as e:
        result = type(e), e.args if isinstance(e, KeyError) else ()
    return result, state.marks, state.days, state.line, state.fixed, state.open, state.lists, row.day, row.names


@pytest.mark.parametrize(("body", "refusals"), [
    ("return self.marks[name]", 1),
    ("del self.marks[name]", 1),
    ("return self.marks.pop(name)", 1),
    ("self.marks[name] += k", 1),
    ("points = self.marks[name]\nself.marks[name] = points + k\nreturn points", 1),
    ("return self.days[i]", 1),
    ("self.days[i] = k", 1),
    ("self.days[i] += self.marks[name]", 2),
    ("self.days[i] = self.marks[name]", 2),
    ("del self.days[i]", 1),
    ("return self.days.pop(i)", 1),
    ("return self.days.pop()", 1),
    ("return self.line.popleft()", 1),
    ("return self.line.pop()", 1),
    ("return heappop(self.days)", 1),
    ("self.days.remove(k)", 1),
    ("self.line.remove(k)", 1),
    ("self.open.remove(k)", 1),
    ("return self.days.index(k)", 1),
    ("return self.lists[name][i]", 2),
    ("self.lists[name].append(k)", 1),
    ("self.lists[name].pop(i)", 2),
    ("return self.rows[i].names[k]", 2),
    ("return self.days[self.marks[name]]", 2),
    ("return (self.marks[name], self.days[i], self.fixed[1])", 2),
    ("if self.marks[name] > k:\n    return self.days[i]\nreturn self.days[k]", 3),
    ("for day in self.lists[name]:\n    k += day\nreturn k", 1),
    ("return sum(self.lists[name])", 1),
    ("return name[i]", 1),
    ("return self.marks[name] == k or self.days[i] == k", 1),
    ("return self.days[k] if self.marks[name] > 0 else 0", 1),
])
def test_the_errors_of_python_as_statements(body: str, refusals: int) -> None:
    plain, explicit, text = methods(body)
    assert text.count("raise ") == refusals
    for seed in range(400):
        assert outcome(plain, seed) == outcome(explicit, seed), seed


@pytest.mark.parametrize(("body", "refusals"), [
    ("self.days.append(k)\nreturn self.marks[name]", 0),                         # after a change
    ("if k > 0:\n    self.days.append(k)\nreturn self.marks[name]", 0),
    ("return (10 // k, self.marks[name])", 0),                                   # another error comes first
    ("return (self.marks[name], 10 // k, self.days[i])", 1),
    ("return self.box.get(k) + self.marks[name]", 0),                            # this `get` is one of the program
    ("return self.days.pop() + self.marks[name]", 1),
    ("name = name + 'a'\nreturn self.marks[name]", 1),
    ("i = k\nreturn self.days[i]", 0),                                           # not the parameter any more, so perhaps no number
    ("try:\n    return self.marks[name]\nexcept KeyError:\n    return 0", 0),
    ("return [self.marks[n] for n in self.lists]", 0),
    ("return self.marks.get(name)", 0),
    ("return self.fixed[0]", 0),
])
def test_no_error_is_reported_before_its_turn(body: str, refusals: int) -> None:
    plain, explicit, text = methods(body)
    assert text.count("raise ") == refusals
    for seed in range(400):
        assert outcome(plain, seed) == outcome(explicit, seed), seed


# --- a class and its model -----------------------------------------------------------------------------------------------

BOARD = '''\
# sibon: 2027
from __future__ import annotations

from bisect import bisect_left, insort

from sibon import implements, invariant, mutating


class Board:
    def __init__(self) -> None:
        self.scores: dict[str, int] = {}

    def score(self, name: str) -> int:
        return self.scores[name]

    @mutating
    def join(self, name: str, points: int) -> None:
        if name in self.scores:
            raise KeyError(name)
        self.scores[name] = points

    @mutating
    def leave(self, name: str) -> None:
        del self.scores[name]

    def place(self, name: str) -> int:
        points = self.scores[name]
        return 1 + sum(1 for other in self.scores.values() if other > points)


@implements(Board)
class FastBoard:
    def __init__(self) -> None:
        self.scores: dict[str, int] = {}
        self.rows: list[tuple[int, str]] = []

    @invariant
    def ordered(self) -> bool:
        return self.rows == sorted([(-points, name) for name, points in self.scores.items()])

    def _board(self) -> Board:
        board = Board()
        board.scores = self.scores.copy()
        return board

    def score(self, name: str) -> int:
        return self.scores[name]

    @mutating
    def join(self, name: str, points: int) -> None:
        if name in self.scores:
            raise KeyError(name)
        self.scores[name] = points
        insort(self.rows, (-points, name))

    @mutating
    def leave(self, name: str) -> None:
        points = self.scores[name]
        self.rows.pop(bisect_left(self.rows, (-points, name)))
        del self.scores[name]

    def place(self, name: str) -> int:
        return bisect_left(self.rows, (-self.scores[name],)) + 1
'''


def reports(old: str = "", new: str = "") -> dict[str, Report]:
    head, separator, fast = BOARD.partition("@implements(Board)")
    assert not old or fast.count(old) == 1
    src = SourceFile("program.py", head + separator + (fast.replace(old, new) if old else fast))
    assert not check(src)
    return {r.function: r for r in prove(src)}


def test_a_sorted_list_beside_a_dictionary_behaves_like_the_dictionary_alone() -> None:
    assert {n: r.verdict for n, r in reports().items() if r.verdict != "proved"} == {}


@pytest.mark.parametrize(("old", "new", "method", "goal"), [
    ("def score(self, name: str) -> int:\n        return self.scores[name]", "def score(self, name: str) -> int:\n        return self.scores.get(name, 0)",
     "FastBoard.score", "KeyError is raised if `Board.score` raises it"),
    ("        points = self.scores[name]\n        self.rows.pop", "        points = self.scores.get(name, 0)\n        if name not in self.scores:\n            return\n        self.rows.pop",
     "FastBoard.leave", "KeyError is raised if `Board.leave` raises it"),
    ("return bisect_left(self.rows, (-self.scores[name],)) + 1", "return bisect_left(self.rows, (-self.scores[name], name)) + 1",
     "FastBoard.place", "the result is that of `Board.place`"),
])
def test_another_behaviour_is_refuted(old: str, new: str, method: str, goal: str) -> None:
    report = reports(old, new)[method]
    assert report.verdict == "refuted" and goal in {o.goal.text for o in report.open}


def test_the_exceptions_of_a_model_are_listed() -> None:
    lines = BOARD.split("\n")
    found = {lines[line - 1].strip().partition("(")[0]: note for line, note in effects(SourceFile("program.py", BOARD)).items()}
    assert found["def score"] == found["def place"] == "can raise KeyError"
    assert found["def leave"].startswith("can raise KeyError") and "def __init__" not in found


def test_an_error_that_the_model_does_not_raise_has_to_be_excluded() -> None:
    """`pop` can raise an IndexError, and no method of the model does."""
    report = reports("bisect_left(self.rows, (-points, name))", "bisect_left(self.rows, (-points, name)) + 1")["FastBoard.leave"]
    assert report.verdict == "refuted" and any(o.goal.kind == "IndexError" or "IndexError" in str(o) for o in report.open)
