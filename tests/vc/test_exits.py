"""What a loop changes on its way out, and what the next round can see."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

# Every function returns 1 or more for some lists: a change is followed by another round, or by the end of the loop.
SEEN = """\
# sibon: 2027
from sibon import SPEC, ensures


def goes_on(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    state = 0
    for x in xs:
        state = 1
        if x == 0:
            continue
        return 0
    return state


def inner(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    state = 0
    for x in xs:
        for y in xs:
            if y == x:
                state = 1
                break
    return state


def caught(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    state = 0
    for x in xs:
        try:
            if x > 0:
                state = 1
                raise ValueError(x)
        except ValueError:
            pass
    return state


def nested_continue(xs: list[int], k: int) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    state = 0
    for x in xs:
        if x > k:
            state = x - k
            if x > k + 1:
                if x > k + 2:
                    continue
            return 0
    return state
"""


@pytest.mark.parametrize("name", ["goes_on", "inner", "caught", "nested_continue"])
def test_a_change_that_another_round_sees(name: str) -> None:
    src = SourceFile("program.py", SEEN)
    assert check(src) == []
    [report] = [r for r in prove(src, [name]) if r.function == name]
    assert [o.goal.kind for o in report.open] == ["postcondition"]
