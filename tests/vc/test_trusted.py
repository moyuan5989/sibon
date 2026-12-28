"""Functions whose contracts are assumed: what they are allowed to say, who relies on them, and when their bodies run."""
import json
import random
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove, run_contracts
from sibon.tool.vc.verify import Report
from fuzz_proofs import false_claim

ROOT = Path(__file__).resolve().parents[2]
PAYOUT = ROOT / "examples" / "interop" / "payout.py"
HEADER = """\
# sibon: 2027
from dataclasses import dataclass
from sibon import SPEC, assume, ensures, raises, requires, trusted


@dataclass(eq=False)
class Refused(Exception):
    code: int


"""
READ = """\
@trusted
def read(text: str) -> int:
    if SPEC:
        raises(ValueError)
        ensures(lambda r: r >= 0)
    import json
    value = json.loads(text)
    if type(value) is not int or value < 0:
        raise ValueError(text)
    return value


"""


def source(text: str) -> SourceFile:
    src = SourceFile("program.py", HEADER + text)
    found = check(src)
    assert not found, [d.render() for d in found]
    return src


def reports(text: str) -> dict[str, Report]:
    return {r.function: r for r in prove(source(text))}


def failures(text: str, name: str = "f", run_trusted: bool = True) -> list[tuple[str, str, str]]:
    outcome = run_contracts(source(text), [name], run_trusted)[name]
    return [(claim.kind, example.call, example.what) for claim, example in outcome.failures]


# --- proofs ----------------------------------------------------------------------------------------------------------

def test_callers_use_the_contract_and_say_so() -> None:
    found = reports(READ + """\
def f(text: str) -> int:
    if SPEC:
        raises(ValueError)
        ensures(lambda r: r > 0 and r == read(text) + 1)
    return read(text) + 1


def g(text: str) -> int:
    try:
        return f(text)
    except ValueError:
        return 0


def h(n: int) -> int:
    m = n
    if SPEC:
        assume(m > 0)
    return m


def i(n: int) -> int:
    return h(n)
""")
    assert {n: (r.verdict, r.trusts, r.relies_on) for n, r in found.items() if n != "<module>"} == {
        "read": ("trusted", (), ()), "f": ("proved", ("read",), ()), "g": ("proved", ("read",), ()), "h": ("proved", (), ()), "i": ("proved", ("h",), ())}


@pytest.mark.parametrize(("contract", "verdict"), [
    ("ensures(lambda r: r > n and r < n)", "contradictory"),
    ("ensures(False)", "contradictory"),
    ("requires(n > 0 and n < 0)", "contradictory"),
    ("ensures(lambda r: 10 // n == r)", "unproved"),
    ("raises(Refused, n < 0, then=lambda e: 10 // e.code == n)", "unproved"),
    ("raises(Refused, n < 0, then=lambda e: e.code == n)", "trusted"),
    ("requires(n != 0)\n        ensures(lambda r: 10 // n == r)", "trusted"),
])
def test_a_contract_has_to_make_sense(contract: str, verdict: str) -> None:
    text = f"@trusted\ndef f(n: int) -> int:\n    if SPEC:\n        {contract}\n    return n\n"
    assert reports(text)["f"].verdict == verdict


def test_nothing_is_known_about_the_body() -> None:
    report = reports("@trusted\ndef g(n: int) -> int:\n    return 1\n\n\n"
                     "def f() -> int:\n    if SPEC:\n        ensures(lambda r: r == 1)\n    return g(0)\n")["f"]
    assert report.verdict == "refuted" and report.open[0].example is not None
    assert ", if g(0) returns " in report.open[0].example.what


def test_command_line(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    path = tmp_path / "module.py"
    path.write_text(HEADER + READ + "def f(text: str) -> int:\n    if SPEC:\n        raises(ValueError)\n    return read(text)\n")
    assert main(["check", str(path)]) == 0
    assert capsys.readouterr().out == f"{path}:12:1: read is trusted, not proved; f relies on it\n"
    assert main(["check", "--json", str(path)]) == 0
    *lines, end = map(json.loads, capsys.readouterr().out.splitlines())
    records = {r["function"]: r for r in lines}
    assert end["status"] == "proved under assumptions" and end["trusted"] == ["read"]
    assert records["module.read"]["verdict"] == "trusted" and records["module.f"]["trusts"] == ["read"]


# --- bodies run only on request ----------------------------------------------------------------------------------------

def test_bodies_run_only_on_request(tmp_path: Path) -> None:
    mark = tmp_path / "ran"
    text = f"""\
@trusted
def g(n: int) -> int:
    open({str(mark)!r}, "w").close()
    return n


def f(n: int) -> int:
    return 10 // g(n)
"""
    assert reports(text)["f"].verdict == "refuted"
    outcomes = run_contracts(source(text))
    assert outcomes["g"].runs == 0 and outcomes["f"].failures
    assert not mark.exists()
    run_contracts(source(text), run_trusted=True)
    assert mark.exists()


def test_a_contract_that_no_answer_was_found_for_says_nothing() -> None:
    text = "@trusted\ndef g(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == n + 123456)\n    return n + 123456\n\n\n" \
        "def f(n: int) -> int:\n    return 10 // g(n)\n"
    outcome = run_contracts(source(text), ["f"])["f"]
    assert outcome.runs == 0 and not outcome.failures


# --- tests of the assumptions --------------------------------------------------------------------------------------------

@pytest.mark.parametrize(("text", "kind", "what"), [
    ("def f(n: int) -> int:\n    if SPEC:\n        requires(n > 1)\n    import random\n    return random.randrange(n)\n",
     "deterministic", "and then returns"),
    ("def f(text: str) -> tuple[str, ...]:\n    return text.split('a')\n", "refinement", "returns ['']"),
    ("def f(n: int) -> int:\n    return n > 0\n", "refinement", "returns False"),
    ("def f(text: str) -> str:\n    if SPEC:\n        ensures(lambda r: len(r) == len(text))\n    return text.upper()\n",
     "postcondition", "SS"),
    ("def f(text: str) -> int:\n    return int(text)\n", "raises", "raises ValueError"),
    ("def f(n: int) -> int:\n    if SPEC:\n        raises(ValueError, n < 0)\n    return n\n", "raises", "returns -1"),
    ("def f(n: int) -> int:\n    if SPEC:\n        raises(Refused, n < 0, then=lambda e: e.code > 0)\n    if n < 0:\n"
     "        raise Refused(n)\n    return n\n", "raises", "raises Refused(code=-1)"),
    ("def f(n: int) -> int:\n    if SPEC:\n        raises(ValueError)\n    class Both(ValueError, IndexError):\n        pass\n"
     "    raise Both\n", "raises", "raises Both()"),
])
def test_wrong_assumptions_are_found(text: str, kind: str, what: str) -> None:
    [(found, _, shown)] = failures("@trusted\n" + text)
    assert found == kind and what in shown


def test_a_subclass_of_a_declared_exception_is_declared() -> None:
    assert failures(READ, "read") == []                         # `json` raises JSONDecodeError


def test_a_trusted_body_owes_the_preconditions_of_what_it_calls() -> None:
    text = "def g(n: int) -> int:\n    if SPEC:\n        requires(n > 0)\n    return 10 // n\n\n\n" \
        "@trusted\ndef f(n: int) -> int:\n    return g(n)\n"
    assert [kind for kind, _, _ in failures(text)] == ["precondition"]


def test_lines_that_no_run_reached_are_reported() -> None:
    text = "@trusted\ndef f(n: int) -> int:\n    if n == 5678:\n        return 0\n    return max([m for m in (1, 2)])\n"
    assert run_contracts(source(text), run_trusted=True)["f"].unreached == ()       # near a constant of the program
    text = text.replace("n == 5678", "n * n == 123454321")
    assert run_contracts(source(text), run_trusted=True)["f"].unreached == (HEADER.count("\n") + 4,)


# --- the example ----------------------------------------------------------------------------------------------------------

def test_the_example_is_proved_and_its_assumption_holds_in_every_run() -> None:
    text = PAYOUT.read_text()
    src = SourceFile("payout.py", text)
    assert {r.function: r.verdict for r in prove(src)} == {
        "<module>": "proved", "read_request": "trusted", "weight": "proved", "split": "proved"}
    outcome = run_contracts(src, ["read_request"], run_trusted=True)["read_request"]
    assert not outcome.failures and not outcome.unreached and outcome.runs is not None and 0 < outcome.raised < outcome.runs
    wrong, runs = false_claim("split", text, random.Random(1))
    assert wrong is None and runs > 10
