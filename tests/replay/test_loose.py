"""Outcomes that a contract allows besides the real one."""
from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, run_contracts

HEADER = "# sibon: 2027\nfrom dataclasses import dataclass\nfrom sibon import SPEC, Mut, ensures, mutating, old, raises, requires, trusted, invariant\n\n"


def loose(text: str, name: str = "f") -> str | None:
    src = SourceFile("program.py", HEADER + text)
    assert [d.render() for d in check(src)] == []
    outcome = run_contracts(src, [name])[name]
    assert outcome.runs and not outcome.failures
    return None if outcome.loose is None else f"{outcome.loose.call}: {outcome.loose.what}"


LARGEST = "def f(xs: tuple[int, ...]) -> int:\n    if SPEC:\n        raises(ValueError, len(xs) == 0)\n        ensures(lambda r: {})\n" \
    "    if len(xs) == 0:\n        raise ValueError\n    return max(xs)\n"
CLEAR = "def f(xs: Mut[list[int]]) -> None:\n    if SPEC:\n        ensures({})\n    xs.clear()\n"
TAKE = """@dataclass(slots=True)
class Box:
    n: int
    @mutating
    def take(self, k: int) -> None:
        if SPEC:
            raises(ValueError, k > self.n{})
            ensures(self.n == old(self.n) - k)
        if k > self.n:
            raise ValueError
        self.n -= k
"""


@pytest.mark.parametrize(("text", "name", "found"), [
    (LARGEST.format("all(x <= r for x in xs)"), "f", "f((0,)): returns 0; the contract also allows 1"),
    (LARGEST.format("all(x <= r for x in xs) and r in xs"), "f", None),
    (CLEAR.format("len(xs) <= len(old(xs))"), "f", "f([0]): leaves xs = []; the contract also allows xs = [0]"),
    (CLEAR.format("len(xs) == 0"), "f", None),
    (TAKE.format(""), "Box.take", None),
    (TAKE.format(", then=True"), "Box.take", "Box.take(Box(n=0), 1): raises ValueError() and leaves self = Box(n=0); the contract also allows self = Box(n=1)"),
    (TAKE.format(", then=True)\n            raises(ValueError, False"), "Box.take",
     "Box.take(Box(n=0), 1): raises ValueError() and leaves self = Box(n=0); the contract also allows self = Box(n=1)"),
    (TAKE.format(", then=self.n == old(self.n)"), "Box.take", None),
    ("def f(n: int) -> int:\n    return n + 1\n", "f", None),
    ("def f(n: int) -> bool:\n    if SPEC:\n        ensures(lambda r: r or n < 5)\n    return n >= 5\n\n"
     "def g(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: f(r))\n    return 5\n", "f", None),
    ("def f(n: int) -> int:\n    if SPEC:\n        requires(n >= 0)\n        ensures(lambda r: r >= 0)\n    i = 0\n    while i < n:\n        i += 1\n    return i\n\n"
     "def g(f: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == f)\n    return f\n", "f", "f(0): returns 0; the contract also allows 1"),
    ("def f(n: int) -> str:\n    if SPEC:\n        ensures(lambda r: len(r) >= 220)\n    return 'a' * 220\n", "f",
     f"f(0): returns {'a' * 220!r}; the contract also allows {'a' * 221!r}"),
], ids=["a result", "a determined result", "an argument", "a determined argument", "unchanged after an exception", "after an exception", "a clause whose condition does not hold", "kept after an exception",
        "no contract", "a word of another contract", "a parameter with the same name", "a difference at the end"])
def test_other_outcomes(text: str, name: str, found: str | None) -> None:
    assert loose(text, name) == found


SEND = """from sibon import Capability, calls
from typing import Protocol
class Post(Capability, Protocol):
    @mutating
    def send(self, text: str) -> bool:
        raise NotImplementedError
def f(sent: Mut[list[str]], post: Mut[Post], text: str) -> bool:
    if SPEC:
        ensures(lambda r: {})
    done = post.send(text)
    if done:
        sent.append(text)
    return done
"""


def test_other_outcomes_for_the_same_answers() -> None:
    found = loose(SEND.format("not r or text in sent"))
    assert found is not None
    assert re.fullmatch(r"f\(.*, Post\(\), ('.*')\): returns True; the contract also allows False, if Post\.send\(Post\(\), \1\) returns True", found)
    assert loose(SEND.format("r == calls(post.send)[0].result and sent == (old(sent) + [text] if r else old(sent))")) is None


def test_results_that_depend_on_trusted_functions_are_not_compared() -> None:
    src = SourceFile("program.py", HEADER + """@trusted
def size(path: str) -> int:
    return len(path)
def f(path: str) -> int:
    if SPEC:
        ensures(lambda r: r == 0 or r > 0)
    return abs(size(path))
""")
    outcome = run_contracts(src, ["f"])["f"]
    assert (outcome.compared, outcome.uncompared) == (0, "its result depends on trusted functions")


def test_a_clause_that_is_not_defined_for_another_result() -> None:
    text = "def f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: 12 // r == 6 and r > 0)\n    return 2\n"
    assert loose(text) is None


def test_invented_answers() -> None:
    text = "@trusted\ndef coin() -> bool:\n    return True\n\ndef f() -> bool:\n    if SPEC:\n        ensures(lambda r: r == coin())\n    return coin()\n"
    assert loose(text) is None


BOX = """@dataclass(frozen=True, slots=True)
class Box:
    n: int
    @invariant
    def ok(self) -> bool:
        {}
"""


@pytest.mark.parametrize("body", ["while self.n == 0:\n            pass\n        return True", "return 2 ** self.n > 0"], ids=["endless", "undefined"])
def test_the_search_for_failures_comes_first(body: str) -> None:
    """The invariant does not end, or is not defined, for a value that no run makes."""
    text = HEADER + BOX.format(body) + "def f(late: bool) -> Box:\n    if SPEC:\n        ensures(lambda r: r.n == 1)\n    return Box(2) if late else Box(1)\n"
    outcome = run_contracts(SourceFile("program.py", text), ["f"])["f"]
    assert [e.call for _, e in outcome.failures] == ["f(True)"] and outcome.loose is None


def test_a_run_that_does_not_end_has_no_outcome() -> None:
    text = "def f() -> int:\n    if SPEC:\n        ensures(lambda r: r >= 0)\n    n = 0\n    while n < 10 ** 9:\n        n += 1\n    return n\n"
    outcome = run_contracts(SourceFile("program.py", HEADER + text), ["f"])["f"]
    assert outcome.unfinished == "f()" and outcome.loose is None


WEAK = "def {0}(n: int) -> int:\n    if SPEC:\n        requires(n >= 0)\n        ensures(lambda r: r >= 0)\n    return n\n\n"


def test_what_the_command_shows(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    def shown(*arguments: str, **files: str) -> list[str]:
        paths = [tmp_path / f"{name}.py" for name in files]
        for path, text in zip(paths, files.values(), strict=True):
            path.write_text(HEADER + text)
        main(["test", *arguments, *map(str, paths)])
        return [line.replace(f"{tmp_path}/", "") for line in capsys.readouterr().out.splitlines() if not line.startswith("    ")]

    def weak(*names: str) -> str:
        return "".join(WEAK.format(name) for name in names)

    def says(name: str, file: str = "m", line: int = 5) -> str:
        return f"{file}.py:{line}:1: the contract of {name} allows another outcome"

    wrong = "def f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == n)\n    return n + 1\n"
    sized = "class Row:\n    def __init__(self) -> None:\n        self.n: int = 1\n    def __len__(self) -> int:\n" \
        "        if SPEC:\n            ensures(lambda r: r >= 0)\n        return max(self.n, 0)\n"
    assert shown(m=weak("a", "_b", "_c__")) == [says("a")]
    assert shown("--fn", "_b", m=weak("a", "_b")) == [says("_b", line=11)]
    assert shown(m=weak("a"), k=weak("a")) == [says("a"), says("a", "k")]
    assert any("the contract of Row.__len__ allows" in line for line in shown(m=sized))
    assert shown(m=weak("a", "b", "c", "d", "e")) == [says("a"), says("b", line=11), says("c", line=17), "other contracts that allow another outcome: d, e; `--fn NAME` shows it"]
    assert [line.partition(": ")[2] for line in shown(m=weak("a") + wrong)] == ["postcondition: r == n"]
    records = {r["function"]: r for r in map(json.loads, shown("--json", m=weak("a") + wrong))}
    assert records["m.a"]["loose"] is not None and records["m.f"]["failures"]
