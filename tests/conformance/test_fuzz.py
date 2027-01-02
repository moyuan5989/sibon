"""Short, repeatable runs of the fuzzers in conformance/, which can run for longer."""
from __future__ import annotations

import random
import re
import subprocess
import sys
from pathlib import Path

import pytest

from fuzz_proofs import DEFECTS, false_claim, verdict

CONFORMANCE = Path(__file__).resolve().parents[2] / "conformance"


def fuzz(script: str, *options: str) -> tuple[int, str, dict[str, int]]:
    # A process of its own: the fuzzers fork, which is unsafe in a process that has threads.
    result = subprocess.run([sys.executable, str(CONFORMANCE / script), "--seconds", "60", *options],
                            capture_output=True, text=True, timeout=400)
    counts = {k: int(v) for k, v in re.findall(r"(\w+): (\d+)", result.stdout.splitlines()[-1])}
    return result.returncode, result.stdout + result.stderr, counts


@pytest.mark.parametrize("command", [("fuzz_types.py",), ("fuzz_values.py",), ("fuzz_values.py", "--generate", "ownership"),
                                     ("fuzz_values.py", "--generate", "names"), ("fuzz_values.py", "--generate", "flow"),
                                     ("fuzz_values.py", "--generate", "views")])
def test_accepted_programs_behave_as_specified(command: tuple[str, ...]) -> None:
    code, output, counts = fuzz(*command, "--programs", "1500")
    assert code == 0, output
    assert counts["accepted"] > (10 if "names" in command else 100)     # few programs that reuse names are well typed


@pytest.mark.parametrize("options", [("--programs", "2500"), ("--generate", "ownership", "--programs", "300"),
                                     ("--generate", "names", "--programs", "60"), ("--generate", "flow", "--programs", "600"),
                                     ("--generate", "families", "--programs", "120"), ("--generate", "views", "--programs", "200"),
                                     ("--trust", "--generate", "flow", "--programs", "1000"),
                                     ("--deep", "--programs", "1500"), ("--deep", "--generate", "flow", "--programs", "600"),
                                     ("--objects", "--programs", "40", "--seconds", "300"), ("--infer", "--programs", "1000"), ("--infer", "--generate", "flow", "--programs", "400")])
def test_proofs_hold_in_cpython(options: tuple[str, ...]) -> None:
    enough = 6 if "--objects" in options else 26
    code, output, counts = fuzz("fuzz_proofs.py", "--at-least", str(enough), *options)
    assert code == 0, output
    assert counts["accepted"] >= enough


# A file whose variants show the defect. Drawn from all of them, every new file would change the odds.
SHOWN_BY = {
    "loops_change_nothing": "loops", "no_index_check": "sequences", "no_key_check": "dictionaries", "no_termination": "integers",
    "procedures_change_nothing": "constructors", "first_exception_wins": "records", "finally_runs_once": "records",
    "trusted_bodies_are_known": "integers", "callee_never_raises": "records", "methods_keep_invariants": "stores",
    "facts_of_other_functions": "same_names", "rounds_share_variables": "rounds", "names_keep_old_values": "part_names",
    "broken_invariants_are_known": "breaks",
}


@pytest.mark.parametrize("defect", DEFECTS)
def test_the_proof_fuzzer_notices_a_broken_verifier(defect: str) -> None:
    more = {"trusted_bodies_are_known": ["--trust"], "methods_keep_invariants": ["--objects"]}.get(defect, [])
    code, output, _ = fuzz("fuzz_proofs.py", "--defect", defect, "--module", SHOWN_BY[defect], "--programs", "4000", "--seconds", "300", "--seed", "0", *more)
    assert code == 1 and "failures: 1" in output, output


def test_a_broken_promise_of_an_inner_call_excuses_the_outer_one() -> None:
    text = """\
# sibon: 2027
from sibon import SPEC, decreases, ensures


def halves(n: int) -> int:
    if SPEC:
        ensures(lambda r: r >= 1)
        decreases(n)
    return 0 if n <= 0 else 1 // halves(n // 2)
"""
    outcome, claims, open_, _ = verdict("halves", text)
    assert outcome == "unproved" and [claims[i].kind for i in open_] == ["postcondition"]
    assert false_claim("halves", text, random.Random(1), claims, open_)[0] is None
    division = {i for i, c in enumerate(claims) if "ZeroDivisionError" in c.kind}
    assert "returns 0" in (false_claim("halves", text, random.Random(1), claims, division)[0] or "")
