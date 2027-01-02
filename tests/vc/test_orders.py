"""Sorting in two steps: equal elements keep their order, and nothing else is known about them."""
from pathlib import Path

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

CORPUS = (Path(__file__).resolve().parents[2] / "conformance" / "proofs" / "orders.py").read_text()


@pytest.mark.parametrize(("function", "old", "new"), [
    ("by_weight", "sorted(sorted(weights), key=lambda name: weights[name], reverse=True)", "sorted(list(weights), key=lambda name: weights[name], reverse=True)"),
    ("by_weight", "sorted([(-weight, name) for name, weight in weights.items()])", "sorted([(weight, name) for name, weight in weights.items()], reverse=True)"),
    ("lightest_first", "(weight, 0, n)", "(weight, -n, n)"),
    ("lightest_first", "return sorted(sorted(weights), key", "return sorted(sorted(weights, reverse=True), key"),
    ("first_come", "ticks[list(weights)[i]] < ticks", "ticks[list(weights)[i]] > ticks"),
    ("first_come", "return sorted(list(weights), key", "return sorted(sorted(weights), key"),
    ("same_last_digit", "sorted(sorted(xs), key", "sorted(xs, key"),
    ("heavier", "if weights[n] > limit])\n\n", "if weights[n] >= limit])\n\n"),
    ("Scale.heavier", "if self.weight(n) > limit", "if self.weight(n) < limit"),
])
def test_wrong_orders_are_refuted(function: str, old: str, new: str) -> None:
    at = CORPUS.index(old, CORPUS.index(f"def {function.rpartition('.')[2]}", CORPUS.index("class Scale") if "." in function else 0))
    src = SourceFile("program.py", CORPUS[:at] + new + CORPUS[at + len(old):])
    assert not check(src)
    [found] = prove(src, [function])
    assert found.verdict == "refuted", found
