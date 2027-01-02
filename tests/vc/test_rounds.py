"""Equal comprehensions, round by round."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

TREES = """\
# sibon: 2027
from sibon import SPEC, ensures, requires


def row(place: int, width: int) -> int:
    if SPEC:
        requires(width > 0)
    return place // width * width


def height(trees: list[tuple[int, int]], width: int, start: int) -> tuple[int, int]:
    if SPEC:
        requires(width > 0)
    found = [h for p, h in trees if row(p, width) == row(start, width)]
    return len(found), sum(found)


def rows(trees: list[tuple[int, int]], counts: dict[int, int], sums: dict[int, int], width: int, least: int) -> list[tuple[int, int, int]]:
    if SPEC:
        requires(width > 0)
        requires(all(counts[s] == len([h for p, h in trees if p // width * width == s]) and counts[s] > 0 for s in counts))
        requires(all(s in sums and sums[s] == sum([h for p, h in trees if p // width * width == s]) for s in counts))
        requires(all(p // width * width in counts for p, _ in trees))
        ensures(lambda r: r == [(s, height(trees, width, s)[0], height(trees, width, s)[1])
                                for s in sorted({row(p, width) for p, _ in trees}) if s + width > least])
    return [(s, counts[s], sums[s]) for s in sorted(counts) if s + width > least]
"""
WRONG = {
    "condition": ("for s in sorted(counts) if s + width > least", "for s in sorted(counts) if s + width >= least"),
    "item": ("(s, counts[s], sums[s]) for", "(s, sums[s], counts[s]) for"),
    "order": ("for s in sorted(counts) if", "for s in counts if"),
    "source": ("for s in sorted(counts) if", "for s in sorted(counts)[1:] if"),
}


def verdict(text: str) -> str:
    src = SourceFile("trees.py", text)
    assert check(src) == []
    [report] = [r for r in prove(src, ["rows"]) if r.function == "rows"]
    return report.verdict


def test_every_round_is_the_same() -> None:
    assert verdict(TREES) == "proved"


@pytest.mark.parametrize("change", WRONG.values(), ids=WRONG)
def test_one_round_is_different(change: tuple[str, str]) -> None:
    assert TREES.count(change[0]) == 1
    assert verdict(TREES.replace(*change)) != "proved"
