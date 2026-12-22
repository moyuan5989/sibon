"""A short, repeatable run of the type-soundness fuzzer. Longer runs: conformance/fuzz_types.py."""
from __future__ import annotations

import fuzz_types


def test_accepted_mutants_have_no_type_errors() -> None:
    counts, failures = fuzz_types.fuzz(fuzz_types.seeds(), seed=0, seconds=60, limit=1500)
    assert failures == []
    assert counts["accepted"] > 100
