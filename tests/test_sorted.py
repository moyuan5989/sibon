"""What is known about `sorted` next to comprehensions and to other lists with the same elements."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import prove

HEADER = """\
# sibon: 2027
from sibon import SPEC, ensures, requires


def f(xs: list[int], jobs: list[tuple[int, str]], more: list[tuple[int, str]], k: int) -> bool:
    if SPEC:
"""


def verdict(requires: str, ensures: str) -> str:
    src = SourceFile("program.py", f"{HEADER}        requires({requires})\n        ensures({ensures})\n    return True\n")
    return next(r.verdict for r in prove(src) if r.function == "f")


@pytest.mark.parametrize(("requires", "ensures"), [
    ("k > 0", "sorted([x for x in xs if x > k]) == [x for x in sorted(xs) if x > k]"),
    ("k > 0", "sorted([j for j in jobs if j[0] != k]) == [j for j in sorted(jobs) if j[0] != k]"),
    ("k > 0", "sorted([j for j in jobs if j[1] != ''], key=lambda j: j[0]) == [j for j in sorted(jobs, key=lambda j: j[0]) if j[1] != '']"),
    ("k > 0", "sorted([x for x in xs if x > k], reverse=True) == [x for x in sorted(xs, reverse=True) if x > k]"),
    ("jobs == more + [(k, 'a')]", "sorted(jobs) == sorted([(k, 'a')] + more)"),
])
def test_known(requires: str, ensures: str) -> None:
    assert verdict(requires, ensures) == "proved"


@pytest.mark.parametrize(("requires", "ensures"), [
    ("k > 0", "sorted([x for x in xs if x > k]) == [x for x in xs if x > k]"),
    ("k > 0", "sorted([j for j in jobs if j[0] != k], key=lambda j: j[0]) == [j for j in sorted(jobs) if j[0] != k]"),
    ("jobs == more + [(k, 'a')]", "sorted(jobs, key=lambda j: j[0]) == sorted([(k, 'a')] + more, key=lambda j: j[0])"),
    ("sorted(jobs) == sorted(more)", "jobs == more"),
])
def test_wrong(requires: str, ensures: str) -> None:
    assert verdict(requires, ensures) == "refuted"
