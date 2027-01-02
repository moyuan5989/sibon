"""Changes at one key: what is made with a dictionary or a set changes at one place, and only if that key is looked up."""
from pathlib import Path

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

CORPUS = (Path(__file__).resolve().parents[2] / "conformance" / "proofs" / "lookups.py").read_text()


@pytest.mark.parametrize(("function", "old", "new"), [
    ("one_less", "before[:i] + before[i + 1:]", "before[:i] + before[i:]"),
    ("one_less", "    del left[name]\n", ""),
    ("comes_last", "max(0, max(ticks.values(), default=0)) + 1", "max(0, max(ticks.values(), default=0))"),
    ("comes_last", "+ [name]", ""),
    ("put_again", "max(0, max(ticks.values(), default=0)) + 1", "min(0, min(ticks.values(), default=0))"),
    ("put_again", "    del known[name]\n", ""),
    ("one_row_moves", "(-weight, now, name)", "(-weight, now + 1, name)"),
    ("one_row_moves", "(-weights[name], ticks[name], name)", "(-weight, ticks[name], name)"),
    ("one_is_hidden", " and name not in hidden", ""),
    ("one_is_hidden", "before[:i] + before[i + 1:]", "before[:i]"),
    ("hidden_elsewhere", "name not in weights", "name not in hidden"),
    ("heavier", "if weights[n] > limit])", "if weights[n] >= limit])"),
    ("heavier", "if weights[n] > limit])", "if weights[n] > -limit])"),
])
def test_wrong_changes_are_refuted(function: str, old: str, new: str) -> None:
    at = CORPUS.index(old, CORPUS.index(f"def {function}("))
    src = SourceFile("program.py", CORPUS[:at] + new + CORPUS[at + len(old):])
    assert not check(src)
    [found] = prove(src, [function])
    assert found.verdict == "refuted", found
