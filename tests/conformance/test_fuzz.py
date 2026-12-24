"""Short, repeatable runs of the fuzzers in conformance/, which can run for longer."""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

import pytest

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
