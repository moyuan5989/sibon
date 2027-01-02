"""The search for counterexamples: what it finds, what it says, and when it stops."""
import json
import os
import random
import sys
import threading
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
from typing import Annotated, Any, NoReturn

import pytest
from annotated_types import Ge

from sibon import Mut
from sibon.tool.cli import main
from sibon.tool.replay import search, triage
from sibon.tool.replay.program import OutOfSteps, Program, Skipped
from sibon.tool.replay.triage import Outcome
from sibon.tool.replay.values import Values, conforms, separate
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, run_contracts

HEADER = """\
# sibon: 2027
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Annotated
from annotated_types import Ge
from sibon import SPEC, Mut, assume, decreases, done, ensures, ghost, implies, invariant, lemma, old, raises, requires


"""


def outcome(text: str, name: str = "f") -> Outcome:
    src = SourceFile("program.py", HEADER + text)
    found = check(src)
    assert not found, [d.render() for d in found]
    return run_contracts(src, [name])[name]


def failures(text: str, name: str = "f") -> list[tuple[str, str, str]]:
    return [(claim.kind, example.call, example.what) for claim, example in outcome(text, name).failures]


# --- values -------------------------------------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Leaf:
    value: int


@dataclass(frozen=True, slots=True)
class Node:
    left: "Tree"
    right: "Tree"


type Tree = Leaf | Node


@pytest.mark.parametrize("hint", [int, bool, str, int | None, tuple[int, bool], tuple[int, ...], list[list[int]], dict[int, bool],
                                  Annotated[int, Ge(1)], Mut[list[int]], Tree, list[Tree]])
def test_small_values_are_distinct_and_of_the_type(hint: Any) -> None:
    values = Values()
    found = [v for size in range(6) for v in islice(values.of_size(hint, size), 2000)]
    assert found and all(conforms(v, hint) for v in found)
    assert len({repr(v) for v in found}) == len(found)


@pytest.mark.parametrize("hint", [int, bool, str, int | None, tuple[int, bool], tuple[int, ...], list[list[int]], dict[int, bool], set[int],
                                  Annotated[int, Ge(1)], Mut[list[int]], Tree, list[Tree]])
def test_a_value_near_another_one_is_of_the_type(hint: Any) -> None:
    values, rng = Values([7], ["one", "two"]), random.Random(0)
    value = values.random(hint, rng)
    found = [value := values.near(hint, value, rng) for _ in range(300)]
    assert conforms(value, hint) and len({repr(v) for v in found}) > 1
    assert sum(conforms(v, hint) for v in found) > 250          # the runs leave out the ones that a condition excludes


# --- failures -----------------------------------------------------------------------------------------------------

def test_an_error_that_needs_a_history() -> None:
    assert failures("""\
@dataclass(frozen=True, slots=True)
class Event:
    minute: int
    action: str


NEXT: dict[tuple[str, str], str] = {("new", "pay"): "paid", ("paid", "pack"): "packed", ("packed", "ship"): "sent", ("sent", "return"): "new"}


def f(events: list[Event]) -> str:
    if SPEC:
        raises(ValueError)
        ensures(lambda r: len(events) < 4 or r != "new")
    state, last = "new", 0
    for e in events:
        if e.minute < last or (state, e.action) not in NEXT:
            raise ValueError("not now")
        state, last = NEXT[(state, e.action)], e.minute
    return state
""")


def test_an_invariant_that_is_false_in_a_real_run() -> None:
    assert failures("""\
def f(n: int) -> int:
    if SPEC:
        requires(n >= 0)
    i = 0
    while i < n:
        if SPEC:
            invariant(i < n)
            invariant(i % 2 == 0)
            decreases(n - i)
        i += 1
    return i
""") == [("invariant on entry", "f(0)", "is false before the first round with i = 0"),
         ("invariant preserved", "f(1)", "is false after 1 round with i = 1"),
         ("invariant preserved", "f(1)", "is false after 1 round with i = 1")]


def test_a_loop_can_break_an_invariant_of_self() -> None:
    """It has to hold again at the end."""
    text = """\
@dataclass(slots=True)
class Range:
    lo: int
    hi: int

    @invariant
    def ordered(self) -> bool:
        return self.lo <= self.hi

    @mutating
    def reset(self) -> int:
        self.hi = -1
        self.lo = 5
        k = 0
        for i in range(3):
            k += i{change}
        self.hi = {last}
        return k
"""
    text = "from sibon import mutating\n" + text
    for change in ("", "\n            self.lo = 5"):
        assert failures(text.replace("{change}", change).replace("{last}", "9"), "Range.reset") == []
        assert {kind for kind, _, _ in failures(text.replace("{change}", change).replace("{last}", "4"), "Range.reset")} == {"class invariant"}


def test_a_ghost_variable_keeps_its_value() -> None:
    assert failures("""\
def f(xs: Mut[list[int]]) -> None:
    if SPEC:
        before = xs
        first: list[int] = before
    xs.append(1)
    if SPEC:
        assert before == old(xs) and first == before
""") == []


def test_the_elements_that_a_loop_has_consumed() -> None:
    text = """\
def f(xs: tuple[int, ...]) -> int:
    n = 0
    for x in xs:
        if SPEC:
            invariant(n == len(done(xs)){change})
        n += 1
    return n
"""
    assert failures(text.replace("{change}", "")) == []
    assert failures(text.replace("{change}", " and len(done(xs)) < 2")) == \
        [("invariant preserved", "f((0, 0))", "is false after 2 rounds with n = 2, x = 0")]


def test_the_characters_that_a_loop_has_consumed() -> None:
    text = """\
def f(s: str) -> str:
    out = ""
    for c in s:
        if SPEC:
            invariant(out == done(s){change})
        out += c
    return out
"""
    assert failures(text.replace("{change}", "")) == []
    assert [f[:2] for f in failures(text.replace("{change}", " and len(done(s)) < 1"))] == [("invariant preserved", "f('a')")]


def test_an_exception_that_a_finally_block_replaces() -> None:
    text = """\
def f(xs: list[int], n: int) -> int:
    try:
        if n == 0:
            return xs[1]
    {handler}
    finally:
        n = 1 // len(xs)
    return n
"""
    message = "integer division or modulo by zero" if sys.version_info < (3, 14) else "division by zero"
    assert failures(text.replace("    {handler}\n", "")) == [
        ("no IndexError", "f([], 0)", "raises IndexError('list index out of range')"),
        ("no ZeroDivisionError", "f([], 0)", f"raises ZeroDivisionError('{message}')")]
    assert failures(text.replace("{handler}", "except IndexError:\n        n = 2")) == [
        ("no ZeroDivisionError", "f([], 0)", f"raises ZeroDivisionError('{message}')")]


def test_a_specification_can_use_old_and_implies() -> None:
    text = """\
def f(xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures(implies(len(old(xs)) > 0, xs[0] == old(xs)[0]) and len(xs) == len(old(xs)) + 1)
    xs.{change}
"""
    assert failures(text.replace("{change}", "append(1)")) == []
    assert failures(text.replace("{change}", "insert(0, 1)")) == [("postcondition", "f([0])", "returns None and leaves xs = [1, 0]")]


def test_a_specification_can_call_a_ghost_function() -> None:
    text = """
@ghost
def low(xs: tuple[int, ...]) -> bool:
    return implies(len(xs) > 0, xs[0] < 10)

def f(xs: tuple[int, ...]) -> int:
    if SPEC:
        requires(low(xs))
        ensures(lambda r: r < LIMIT)
    return xs[0] if len(xs) > 0 else 0
"""
    assert failures(text.replace("LIMIT", "10")) == []
    assert failures(text.replace("LIMIT", "3"))[0][0] == "postcondition"


def test_calls_are_checked_against_the_contract_of_the_callee() -> None:
    assert failures("""\
def g(xs: Mut[list[int]], n: Annotated[int, Ge(0)]) -> int:
    if SPEC:
        requires(n < len(xs))
    return xs.pop(n)


def f(xs: Mut[list[int]], n: int) -> int:
    return g(xs, n)
""") == [("precondition", "f([], 0)", "calls g([], 0)"), ("refinement", "f([], -1)", "calls g([], -1)")]


def test_a_record_with_a_refined_field() -> None:
    assert failures("""\
@dataclass(frozen=True, slots=True)
class Price:
    cents: Annotated[int, Ge(0)]


def f(n: int) -> Price:
    return Price(n)
""") == [("refinement", "f(-1)", "makes cents = -1")]


def test_a_proof_block_does_not_change_the_run() -> None:
    assert failures("""\
@lemma
def small(n: int) -> None:
    if SPEC:
        requires(n < 2)


def f(n: int) -> int:
    m = n
    if SPEC:
        assert m != 1
        assume(m == 7)
        small(m)
    return m
""") == [("assertion", "f(1)", "is false with m = 1"), ("precondition", "f(2)", "calls small(2)")]


def test_proof_steps_after_the_clauses() -> None:
    assert failures("""\
def f(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        assert n != 1
    total = 0
    for i in range(n):
        if SPEC:
            invariant(total == i)
            assert total != 2
        total += 1
    return total
""") == [("assertion", "f(1)", "is false"), ("assertion", "f(3)", "is false with i = 2, total = 2")]


# --- termination ----------------------------------------------------------------------------------------------------

def test_the_measure_of_a_loop_needs_a_value_only_in_a_round() -> None:
    text = """
def f(n: int) -> int:
    k = 0
    while n < k:
        if SPEC:
            decreases(1 // k)
        k -= 1
    return k
"""
    assert ("ZeroDivisionError" in str(failures(text))) and "f(0)" not in str(failures(text))
    assert failures(text.replace("n < k", "0 < k").replace("1 // k", "k // k")) == []


def test_a_loop_that_comes_back_to_the_same_state() -> None:
    found = failures("""\
def f(n: int) -> int:
    while n != 0:
        n = -n
    return n
""")
    assert [(kind, call) for kind, call, _ in found] == [("termination", "f(1)")]
    assert "the same state" in found[0][2]


def test_a_recursion_with_the_same_arguments() -> None:
    assert failures("def f(n: int) -> int:\n    return 0 if n == 0 else f(n)\n") == \
        [("termination", "f(1)", "calls f(1) again before it returns")]


def test_a_run_that_only_takes_long_proves_nothing() -> None:
    found = outcome("def f(n: int) -> int:\n    while n > 0:\n        n += 1\n    return n\n")
    assert found.failures == () and found.unfinished == "f(1)"
    program = Program(SourceFile("program.py", "def f(n: int) -> int:\n    while n > 0:\n        n += 1\n    return n\n"), "f")
    with pytest.raises(OutOfSteps):
        program.run([1])


def test_a_program_that_does_not_count_its_steps_is_stopped(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(triage, "SECONDS", 2)
    found = outcome("def f(n: int) -> int:\n    return sum(range(10 ** (n + 10))) if n > 0 else 1 // n\n")
    assert found.runs is None and found.reason == "stopped after 2 s"
    assert [e.call for _, e in found.failures] == ["f(0)"]      # what it found before is not lost


def test_a_search_that_takes_long_says_how_far_it_came(monkeypatch: pytest.MonkeyPatch, capfd: pytest.CaptureFixture[str]) -> None:
    ended: list[int] = []

    def end(code: int) -> NoReturn:
        ended.append(code)
        raise SystemExit

    monkeypatch.setattr(search, "SECONDS", 0)
    monkeypatch.setattr(os, "_exit", end)
    trying = search.Search(Program(SourceFile("program.py", "def f(n: int) -> int:\n    return n\n"), "f"), Values())
    trying.runs = 7
    with pytest.raises(SystemExit):
        search.watch(trying, threading.Lock())
    said = json.loads(capfd.readouterr().out)
    assert (said["runs"], said["reason"], ended) == (7, "stopped after 0 s", [0])


def test_random_objects_with_strict_invariants() -> None:
    """Few random objects satisfy the invariant, and two that are taken from the same place share nothing."""
    source = """\
from sibon import mutating


@dataclass(slots=True)
class Box:
    items: list[int]
    total: int

    @invariant
    def fits(self) -> bool:
        return self.total == sum(self.items) * 7 + 1

    @mutating
    def add(self, n: int) -> None:
        self.items.append(n)
        self.total += n * 7


@dataclass(slots=True)
class Pair:
    left: Box
    right: Box


def f(pair: Mut[Pair], n: int) -> None:
    if SPEC:
        ensures(pair.right == old(pair.right))
    pair.left.add(n)
"""
    found = outcome(source)
    assert found.failures == () and found.runs is not None and found.runs >= 1000       # a busy machine does not get to all of them


def test_a_negative_exponent() -> None:
    kind = "exponent is not negative"
    assert failures("def f(n: int) -> int:\n    return 2 ** n\n") == [(kind, "f(-1)", "has the exponent -1")]
    assert failures("def f(n: int) -> int:\n    n **= n - 1\n    return n\n") == [(kind, "f(0)", "has the exponent -1")]


def test_no_object_is_two_parts_of_an_argument() -> None:
    text = """\
def f(grid: Mut[list[list[int]]]) -> None:
    if SPEC:
        ensures(len(grid) < 2 or grid[0] == old(grid)[0] + [1] and grid[1] == old(grid)[1])
    if len(grid) > 0:
        grid[0].append(1)
"""
    assert outcome(text).failures == ()
    row = [1]
    first, second = separate([row, row])
    assert first == second == [1] and first is not second


def test_arguments_that_the_contract_excludes_are_not_tried() -> None:
    text = "from sibon import SPEC, requires\ndef f(n: int) -> int:\n    if SPEC:\n        requires(n > 0)\n    return 1 // n\n"
    program = Program(SourceFile("program.py", text), "f")
    assert program.run([1]) == []
    with pytest.raises(Skipped):
        program.run([0])


# --- the command line ---------------------------------------------------------------------------------------------------

def test_command_line(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    path = tmp_path / "bad.py"
    path.write_text("# sibon: 2027\ndef f(d: dict[str, int], k: str) -> int:\n    return d[k]\n\n\ndef g(n: int) -> int:\n    return n\n")
    assert main(["test", str(path)]) == 1
    assert capsys.readouterr().out == f"{path}:3:12: no KeyError\n    f({{}}, ''): raises KeyError('')\n"
    assert main(["test", "--fn", "g", str(path)]) == 0
    assert main(["test", "--fn", "h", str(path)]) == 2
    capsys.readouterr()
    assert main(["test", "--json", "--fn", "f", str(path)]) == 1
    record = json.loads(capsys.readouterr().out)
    assert record["function"] == "bad.f" and record["failures"][0]["call"] == "f({}, '')"


@pytest.mark.parametrize("handled", [False, True])
def test_monitor_type_error_is_never_a_program_exception(monkeypatch: pytest.MonkeyPatch, handled: bool) -> None:
    def broken(n: int) -> int:
        raise TypeError("monitor")

    body = "    return 2 ** n" if not handled else "    try:\n        return 2 ** n\n    except TypeError:\n        return 0"
    text = HEADER + "def f(n: int) -> int:\n    if SPEC:\n        raises(TypeError)\n" + body + "\n"
    program = Program(SourceFile("program.py", text), "f")
    monkeypatch.setattr(program.monitor, "exponent", broken)
    with pytest.raises(Skipped):
        program.run([3])
