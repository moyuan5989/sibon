"""Lists made from a dictionary, and their sorted copies, when a key goes or gets another value."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = "# sibon: 2027\nfrom bisect import bisect_left, insort\n\nfrom sibon import SPEC, Mut, ensures, requires\n\n\n"
ROWS = "[(-points, name) for name, points in scores.items()]"
HIGH = "[name for name, points in scores.items() if points > 10]"


def verdict(built: str, body: str, given: str = "name in scores") -> str:
    kept = f"kept: Mut[list[{'str' if built == HIGH else 'tuple[int, str]'}]]"
    src = SourceFile("program.py", HEADER + f"""\
def f({kept}, scores: Mut[dict[str, int]], name: str, points: int) -> None:
    if SPEC:
        requires(kept == sorted({built}) and {given})
        ensures(kept == sorted({built}))
    {body}
""")
    assert not check(src)
    [report] = [r for r in prove(src, {"f"}) if r.function == "f"]
    return report.verdict


GO = "kept.pop(bisect_left(kept, (-scores[name], name)))"


@pytest.mark.parametrize("body", [
    f"{GO}; del scores[name]",
    f"points = scores.pop(name); {GO.replace('scores[name]', 'points')}",
    "kept.remove((-scores.pop(name), name))",
    f"{GO}; scores[name] = points; insort(kept, (-points, name))",
    f"{GO}; scores[name] += points; insort(kept, (-scores[name], name))",
])
def test_the_sorted_rows_follow(body: str) -> None:
    assert verdict(ROWS, body) == "proved"


@pytest.mark.parametrize("body", [
    "del scores[name]",
    f"{GO}; scores[name] = points",
    f"{GO}; scores[name] = points; insort(kept, (points, name))",
    f"{GO.replace('_left', '_left').replace('-scores[name]', 'scores[name]')}; del scores[name]",
    f"{GO}; scores[name] = points; kept.append((-points, name))",
])
def test_wrong_rows_do_not_follow(body: str) -> None:
    assert verdict(ROWS, body) != "proved"


def test_a_condition_decides_which_keys_are_listed() -> None:
    go = "kept.pop(bisect_left(kept, name)); del scores[name]"
    assert verdict(HIGH, go, "name in scores and scores[name] > 10") == "proved"
    assert verdict(HIGH, "del scores[name]", "name in scores and scores[name] <= 10") == "proved"
    assert verdict(HIGH, "del scores[name]") != "proved"
    assert verdict(HIGH, "scores[name] = 7", "name in scores and scores[name] <= 10") == "proved"
    assert verdict(HIGH, "scores[name] = 11; insort(kept, name)", "name in scores and scores[name] <= 10") == "proved"
