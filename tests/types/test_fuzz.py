"""A short, repeatable run of the type-soundness fuzzer. Longer runs: conformance/fuzz_types.py."""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

FUZZER = Path(__file__).resolve().parents[2] / "conformance" / "fuzz_types.py"


def test_accepted_mutants_have_no_type_errors() -> None:
    # A process of its own: the fuzzer forks, which is unsafe in a process that has threads.
    result = subprocess.run([sys.executable, str(FUZZER), "--mutants", "1500", "--seconds", "60"],
                            capture_output=True, text=True, timeout=120)
    assert result.returncode == 0, result.stdout + result.stderr
    found = re.search(r"accepted: (\d+)", result.stdout)
    assert found is not None and int(found[1]) > 100
