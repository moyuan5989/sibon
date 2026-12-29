"""Proofs that look at the bodies of called functions, and functions that their only run proves."""
from __future__ import annotations

from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove, run_contracts

START = """# sibon: 2027
from collections.abc import Callable
from sibon import SPEC, Mut, assume, decreases, ensures, mutating, old, raises, requires, trusted


class Clash(Exception):
    pass


class Plan:
    def __init__(self) -> None:
        self.slots: dict[str, int] = {}
        self.count: int = 0

    @mutating
    def add(self, key: str, slot: int) -> int:
        if SPEC:
            raises(ValueError)
            raises(Clash)
            ensures(self.count == old(self.count) + 1)
        if key in self.slots or slot < 0:
            raise ValueError(key)
        for other in self.slots.values():
            if other == slot:
                raise Clash()
        self.slots[key] = slot
        self.count += 1
        return self.count


def steps(n: int) -> int:
    k = 0
    while n > 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        k += 1
    return k


@trusted
def outside(n: int) -> int:
    if SPEC:
        ensures(lambda r: r >= n)
    return n


def positive(n: int) -> int:
    if SPEC:
        requires(n > 0)
    return n


"""


def verdicts(text: str) -> dict[str, str]:
    src = SourceFile("m.py", START + text)
    assert [d.render() for d in check(src)] == []
    return {r.function: r.verdict for r in prove(src)}


@pytest.mark.parametrize(("body", "verdict"), [
    ("    p.add(k, n)\n    assert p.slots[k] == n and n >= 0\n", "proved"),
    ("    p.add(k, n)\n    assert p.slots[k] == n and n > 0\n", "refuted"),
    ("    if n in p.slots.values():\n        return\n    if k in p.slots or n < 0:\n        return\n    p.add(k, n)\n    assert k in p.slots\n", "proved"),
    ("    taken = n in p.slots.values()\n    p.add(k, n)\n    assert not taken\n", "proved"),
    ("    before = p.slots.copy()\n    p.add(k, n)\n    assert p.slots == before | {k: n}\n", "proved"),
    ("    before = p.count\n    p.add(k, n)\n    assert p.count == before + 1 and p.count > 0\n", "proved"),
    ("    p.add(k, n)\n    assert p.count > 1\n", "refuted"),
    ("    plan = Plan()\n    if n >= 0 and k != 'b':\n        a = plan.add(k, n)\n        b = plan.add('b', n + 1)\n        assert (a, b) == (1, 2)\n", "proved"),
    ("    plan = Plan()\n    if n >= 0:\n        plan.add(k, n)\n        plan.add('b', n)\n        assert False\n", "proved"),
])
def test_rules_see_loops_and_more_than_a_contract(body: str, verdict: str) -> None:
    assert verdicts(f"def f(p: Mut[Plan], k: str, n: int) -> None:\n{body}")["f"] == verdict


def test_what_a_contract_declares_may_leave_a_rule_only() -> None:
    found = verdicts("""
def rule(p: Mut[Plan], k: str) -> None:
    p.add(k, 1)
    assert k in p.slots


def stated(p: Mut[Plan], k: str) -> None:
    if SPEC:
        raises(ValueError, k in p.slots)
    p.add(k, 1)
    assert k in p.slots


def misstated(p: Mut[Plan], k: str) -> None:
    if SPEC:
        raises(ValueError, k == "")
    p.add(k, 1)
    assert k in p.slots


def procedure(p: Mut[Plan], k: str) -> None:
    p.add(k, 1)


def missing(d: dict[str, int], k: str) -> None:
    assert d[k] == d[k]
""")
    assert {n: found[n] for n in ("rule", "stated", "misstated", "procedure", "missing")} == {
        "rule": "proved", "stated": "proved", "misstated": "refuted", "procedure": "refuted", "missing": "refuted"}


@pytest.mark.parametrize(("body", "verdict"), [
    ("    assert steps(27) == 111\n", "proved"),
    ("    assert steps(27) == 112\n", "refuted"),
    ("    n = steps(27)\n    assert positive(n - 111) == 0\n", "refuted"),
    ("    n = steps(27)\n    raise ValueError(n)\n", "proved"),
    ("    if SPEC:\n        assume(steps(27) == 112)\n    assert steps(27) == 112\n", "proved"),          # under an assumption
    ("    if SPEC:\n        assert steps(27) == 111\n    assert steps(6) == 8\n", "unproved"),
    ("    assert outside(steps(27)) >= 111\n", "unproved"),
    ("    n = 1\n    while n > 0:\n        n += 1\n", "unproved"),
])
def test_the_only_run_of_a_function_proves_it(body: str, verdict: str) -> None:
    assert verdicts(f"def f() -> None:\n{body}")["f"] == verdict


def test_the_only_run_goes_through_the_functions_that_it_calls() -> None:
    src = SourceFile("m.py", START + "def open_(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r % 7 < 7 and r != n - 1)\n"
                     "    return steps(n) * 0 + n\n\n\ndef f() -> None:\n    assert open_(3) == 3\n")
    found = {r.function: r for r in prove(src)}["f"]
    assert (found.verdict, found.ran, found.relies_on) == ("proved", True, ())


def test_one_open_goal_is_shown(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "m.py"
    file.write_text(START + "def f(n: int) -> None:\n    assert steps(n) != -1\n    assert steps(n + 1) != -1\n")
    assert main(["check", str(file)]) == 1
    short = capsys.readouterr().out
    assert short.count("unproved f/") == 1 and "`--fn f` shows 1 more" in short
    assert main(["check", "--fn", "f", str(file)]) == 1
    assert capsys.readouterr().out.count("unproved f/") == 2


def test_runs_of_rules() -> None:
    src = SourceFile("m.py", START + "def rule(p: Mut[Plan], k: str) -> None:\n    p.add(k, 1)\n    assert k in p.slots\n\n\n"
                     "def procedure(p: Mut[Plan], k: str) -> None:\n    p.add(k, 1)\n")
    outcomes = run_contracts(src, ["rule", "procedure"])
    assert outcomes["rule"].raised and not outcomes["rule"].failures and outcomes["procedure"].failures
