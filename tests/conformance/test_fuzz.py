"""Short, repeatable runs of the fuzzers in conformance/, which can run for longer."""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

import pytest

from fuzz_proofs import DEFECTS

CONFORMANCE = Path(__file__).resolve().parents[2] / "conformance"


def fuzz(script: str, *options: str) -> tuple[int, str, dict[str, int]]:
    # A process of its own: the fuzzers fork, which is unsafe in a process that has threads.
    result = subprocess.run([sys.executable, str(CONFORMANCE / script), "--seconds", "60", *options],
                            capture_output=True, text=True, timeout=120)
    counts = {k: int(v) for k, v in re.findall(r"(\w+): (\d+)", result.stdout.splitlines()[-1])}
    return result.returncode, result.stdout + result.stderr, counts


@pytest.mark.parametrize("command", [("fuzz_types.py",), ("fuzz_values.py",), ("fuzz_values.py", "--generate", "ownership"),
                                     ("fuzz_values.py", "--generate", "names"), ("fuzz_values.py", "--generate", "flow")])
def test_accepted_programs_behave_as_specified(command: tuple[str, ...]) -> None:
    code, output, counts = fuzz(*command, "--programs", "1500")
    assert code == 0, output
    assert counts["accepted"] > (10 if "names" in command else 100)     # few programs that reuse names are well typed


@pytest.mark.parametrize("options", [("--programs", "2500"), ("--generate", "ownership", "--programs", "300"),
                                     ("--generate", "names", "--programs", "60"), ("--generate", "flow", "--programs", "600"),
                                     ("--trust", "--generate", "flow", "--programs", "1000")])
def test_proofs_hold_in_cpython(options: tuple[str, ...]) -> None:
    code, output, counts = fuzz("fuzz_proofs.py", *options)
    assert code == 0, output
    assert counts["accepted"] > 25


@pytest.mark.parametrize("defect", DEFECTS)
def test_the_proof_fuzzer_notices_a_broken_verifier(defect: str) -> None:
    trust = ["--trust"] if defect == "trusted_bodies_are_known" else []
    code, output, _ = fuzz("fuzz_proofs.py", "--defect", defect, "--programs", "4000", *trust)
    assert code == 1 and "failures: 1" in output, output
