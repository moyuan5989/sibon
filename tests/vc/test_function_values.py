"""Functions that can fail as values: it is proved that they do not fail where they are used."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.vc.verify import Report


def reports(text: str) -> dict[str, Report]:
    src = SourceFile("program.py", text)
    assert [d.render() for d in check(src)] == []
    return {r.function: r for r in prove(src)}


FAILING = """\
# sibon: 2027
from sibon import SPEC, requires


def positive(x: int) -> int:
    if x <= 0:
        raise ValueError(x)
    return x


def even(x: int) -> int:
    if SPEC:
        requires(x % 2 == 0)
    return x // 2


def f(xs: list[int], order: list[int], names: list[str]) -> int:
    return len(sorted({}))
"""


@pytest.mark.parametrize(("arguments", "goal"), [
    ("xs, key=positive", "no ValueError"), ("xs, key=even", "precondition"), ("xs, key=order.index", "no ValueError"), ("names, key=int", "no ValueError"),
    ("xs, key=lambda x: positive(x)", "no ValueError"),
])
def test_a_function_value_must_not_fail(arguments: str, goal: str) -> None:
    found = reports(FAILING.format(arguments))["f"]
    assert found.verdict == "refuted" and goal in {o.goal.kind for o in found.open}


def test_a_handler_does_not_hide_a_broken_precondition() -> None:
    """Without parameters a function is proved by its run, in which another function makes the call."""
    text = FAILING.format("xs, key=even") + """

def half(x: int) -> int:
    if SPEC:
        requires(x % 2 == 0)
    return x // 2


def app(g: Callable[[int], int]) -> int:
    return g(1)


def main() -> int:
    try:
        return app(half)
    except ValueError:
        return 0
"""
    (goal,) = reports(text.replace("from sibon import", "from collections.abc import Callable\n\nfrom sibon import"))["main"].open
    assert goal.status == "refuted" and goal.goal.text.startswith("half requires")
