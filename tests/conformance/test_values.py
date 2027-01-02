"""The value semantics of BIR against CPython, on fixed programs. Random ones: test_fuzz.py."""
from __future__ import annotations

import random
import signal
from collections.abc import Iterator
from contextlib import suppress
from pathlib import Path

import pytest
from fuzz_types import on_alarm, seeds
from fuzz_values import Program, accept, from_value, run
from test_holes import ACCEPT_ENTRIES, HOLE_ENTRIES, Entry, execute, expected

from sibon.tool.bir.model import Interpreter, Raised, Value, Violated
from sibon.tool.rules import RULES

BORROW = frozenset(code for code, rule in RULES.items() if rule.stage == "borrow")

HEADER = """\
# sibon: 2027
from sibon import Mut, Own


def push(xs: Mut[list[int]], ys: list[int]) -> None:
    for _ in range(2):
        xs.append(len(ys))


"""

# For each rule, a program that no other rule rejects and that CPython runs differently from the model.
WITNESSES = {
    "S501": "def f(xs: Own[list[int]]) -> list[list[int]]:\n    out = [xs]\n    xs.append(1)\n    return out",
    "S502": "def f(xs: Mut[list[int]]) -> int:\n    n = 0\n    for x in xs:\n        n += x\n        xs.clear()\n    return n",
    "S503": "def f(xs: Mut[list[int]]) -> None:\n    push(xs, xs)",
    "S504": "def f(xs: list[int]) -> list[int]:\n    return xs",
    "S505": "def f(xs: list[int]) -> int:\n    xs.append(1)\n    return 0",
    "S506": "def f(grid: Mut[list[list[int]]]) -> None:\n    grid[0] = grid[1]",
    "S507": "def f(xs: list[int], c: bool) -> int:\n    ys = [1] if c else xs\n    ys.append(1)\n    return 0",
    "S508": "def f(grid: Mut[list[list[int]]]) -> None:\n    for pair in enumerate(grid):\n        pair[1].append(1)",
    "S509": "class Box:\n    def __init__(self) -> None:\n        self.size = 0\n\n    def grow(self) -> int:\n        self.size += 1\n        return 0\n\n\n"
            "def f(xs: list[int]) -> int:\n    box = Box()\n    return box.grow() + box.size",
}


@pytest.fixture(autouse=True)
def alarm() -> Iterator[None]:
    """The limit on the time of one call."""
    saved = signal.signal(signal.SIGALRM, on_alarm)
    yield
    signal.signal(signal.SIGALRM, saved)


def difference(text: str, program: Program) -> str | None:
    for seed in range(5):
        _, problem = run(text, program, random.Random(seed))
        if problem is not None:
            return problem
    return None


def test_every_borrow_rule_has_a_witness() -> None:
    assert WITNESSES.keys() == BORROW


@pytest.mark.parametrize("code", sorted(WITNESSES))
def test_borrow_rule_is_necessary(code: str) -> None:
    text = HEADER + WITNESSES[code] + "\n"
    assert accept(text) is None
    program = accept(text, frozenset({code}))
    assert program is not None
    assert difference(text, program) is not None


def test_corpus_agrees_with_cpython() -> None:
    programs = [(text, program) for text in seeds() if (program := accept(text)) is not None]
    assert len(programs) > 30
    assert [problem for text, program in programs if (problem := difference(text, program)) is not None] == []


def lowered(entry: Entry) -> Program | None:
    """The program without the borrow stage, which most of the holes do not pass."""
    return accept(Path(entry.path).read_text(encoding="utf-8"), BORROW)


@pytest.mark.parametrize("entry", [e for e in HOLE_ENTRIES + ACCEPT_ENTRIES
                                   if e.meta.get("run") == "main()" and lowered(e) is not None], ids=str)
def test_recorded_result_of_the_model(entry: Entry) -> None:
    program = lowered(entry)
    assert program is not None
    found = "value", "a violated obligation"
    with suppress(Violated):
        result: Value | Raised = Interpreter(program.module, program.bodies, disjoint=program.disjoint).run("main", [])[0]
        found = ("raises", result.error.name) if isinstance(result, Raised) \
            else ("value", repr(from_value(result, execute(entry))))
    assert found == expected(entry.meta["model"])
