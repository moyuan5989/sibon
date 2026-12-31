"""Comprehensions with conditions: against each other, and against slices and searches in sorted lists."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from bisect import bisect_left, bisect_right
from dataclasses import dataclass

from sibon import SPEC, ensures, lemma, requires


@dataclass(frozen=True, slots=True)
class Line:
    price: int
    count: int
    paid: bool


def total(line: Line) -> int:
    return line.price * line.count


"""


def verdict(claim: str, given: str = "True") -> str:
    src = SourceFile("program.py", HEADER + f"""\
@lemma
def f(xs: list[int], rows: list[tuple[int, str]], lines: list[Line], scores: dict[str, int], low: int, high: int) -> None:
    if SPEC:
        requires({given})
        ensures({claim})
""")
    assert not check(src)
    [report] = prove(src, {"f"})
    return report.verdict


@pytest.mark.parametrize("claim", [
    "[x for x in xs if x > low] == [x for x in xs if not x <= low]",
    "[x + 1 for x in xs if x > low] == [1 + x for x in xs if x >= low + 1]",
    "len([x for x in xs if x > low]) == sum(1 for x in xs if not x <= low)",
    "sum(total(x) for x in lines) == sum(x.price * x.count for x in lines)",
    "sum(0 if x.paid else x.count for x in lines) == sum(x.count for x in lines if not x.paid)",
    "sum(x.count for x in lines if x.paid) + sum(x.count for x in lines if not x.paid) == sum(x.count for x in lines)",
    "len([x for x in lines if x.paid]) + len([x for x in lines if not x.paid]) == len(lines)",
    "len([x for x in xs if low < x < high]) <= len([x for x in xs if low < x])",
    "sum(x for x in xs if x > 0) >= sum(xs)",
])
def test_conditions_that_choose_alike(claim: str) -> None:
    assert verdict(claim) == "proved"


@pytest.mark.parametrize("claim", [
    "[x for x in xs if x > low] == [x for x in xs if x >= low]",
    "[x + 1 for x in xs if x > low] == [x for x in xs if x > low]",
    "sum(x.count for x in lines if x.paid) + sum(x.count for x in lines if x.paid) == sum(x.count for x in lines)",
    "len([x for x in xs if low < x]) <= len([x for x in xs if low < x < high])",
    "sum(x for x in xs if x > low) >= sum(xs)",
])
def test_conditions_that_choose_differently(claim: str) -> None:
    assert verdict(claim) == "refuted"


@pytest.mark.parametrize("claim", [
    "sum(x.count for x in lines if x.price == low) == 0",
    "sum(x.count if x.price == low else 0 for x in lines) == 0",
    "sum(total(x) for x in lines if x.price == low and not x.paid) == 0",
])
def test_a_sum_over_what_does_not_occur(claim: str) -> None:
    assert verdict(claim, "low not in [x.price for x in lines]") == "proved"
    assert verdict(claim) == "refuted"


def test_a_condition_that_all_elements_meet() -> None:
    assert verdict("[x for x in xs if x > low] == xs", "all(x > high for x in xs) and high >= low") == "proved"
    assert verdict("[x for x in xs if x > low] == xs", "all(x > high for x in xs)") == "refuted"


@pytest.mark.parametrize("claim", [
    "[x for x in xs if x < low] == xs[:bisect_left(xs, low)]",
    "[x for x in xs if x <= low] == xs[:bisect_right(xs, low)]",
    "[x for x in xs if x > low] == xs[bisect_right(xs, low):]",
    "[x for x in xs if low <= x < high] == xs[bisect_left(xs, low):bisect_left(xs, high)]",
    "sum(1 for x in xs if low <= x <= high) == bisect_right(xs, high) - bisect_left(xs, low)",
])
def test_a_range_of_a_sorted_list(claim: str) -> None:
    assert verdict(claim, "xs == sorted(xs) and low <= high") == "proved"
    assert verdict(claim) == "refuted"


def test_a_range_of_sorted_rows() -> None:
    claim = "[name for day, name in rows if low <= day < high] == [name for _, name in rows[bisect_left(rows, (low,)):bisect_left(rows, (high,))]]"
    assert verdict(claim, "rows == sorted(rows) and low <= high") == "proved"
    assert verdict(claim.replace("(high,)", "(high, '')").replace("< high", "<= high"), "rows == sorted(rows) and low <= high") != "proved"


@pytest.mark.parametrize(("place", "number", "wrong"), [
    ("bisect_left(sorted(xs), low)", "len([x for x in xs if x < low])", ("x < low", "x <= low")),
    ("bisect_right(sorted(scores.values()), low)", "sum(1 for points in scores.values() if points <= low)", ("<= low", "< low")),
    ("bisect_left(sorted([(-points, name) for name, points in scores.items()]), (-low,))",
     "len([name for name, points in scores.items() if points > low])", ("> low", ">= low")),
    ("bisect_left(sorted([x for x in xs if x != 3]), low)", "len([x for x in xs if x < low and x != 3])", (" and x != 3", "")),
])
def test_a_place_in_a_sorted_copy_is_a_number_of_elements(place: str, number: str, wrong: tuple[str, str]) -> None:
    assert verdict(f"{place} == {number}") == "proved"
    assert verdict(f"{place} == {number.replace(*wrong)}") == "refuted"
