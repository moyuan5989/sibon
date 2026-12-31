"""`d.keys()` as a set, and `raise AssertionError`."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = "# sibon: 2027\nfrom sibon import SPEC, ensures, requires\n\n\n"


def verdict(params: str, result: str, claim: str, body: str) -> str:
    src = SourceFile("program.py", f"{HEADER}def f({params}) -> {result}:\n    if SPEC:\n        ensures(lambda r: {claim})\n    {body}\n")
    assert [d.render() for d in check(src)] == []
    return next(r.verdict for r in prove(src) if r.function == "f")


@pytest.mark.parametrize(("claim", "body", "expected"), [
    ("all(k in s and k not in d for k in r)", "return s - d.keys()", "proved"),
    ("r == set(d) - s", "return d.keys() - s", "proved"),
    ("r == {k for k in d if k in s}", "return d.keys() & s", "proved"),
    ("all(k in r for k in d)", "return d.keys() | s", "proved"),
    ("r == s", "return s | d.keys()", "refuted"),
])
def test_operators(claim: str, body: str, expected: str) -> None:
    assert verdict("d: dict[str, int], s: set[str]", "set[str]", claim, body) == expected


@pytest.mark.parametrize(("claim", "body", "expected"), [
    ("r == all(k in e for k in d)", "return d.keys() <= e.keys()", "proved"),
    ("not r or 'a' in d", "return {'a'} <= d.keys()", "proved"),
    ("r == (all(k in e for k in d) and all(k in d for k in e))", "return d.keys() == e.keys()", "proved"),
    ("not r or d == e", "return d.keys() == e.keys()", "refuted"),
])
def test_comparisons(claim: str, body: str, expected: str) -> None:
    assert verdict("d: dict[str, int], e: dict[str, int]", "bool", claim, body) == expected


@pytest.mark.parametrize(("test", "expected"), [("n <= 0", "proved"), ("n < 0", "refuted")])
@pytest.mark.parametrize("failure", ["raise AssertionError", "raise AssertionError('no')", "raise AssertionError(f'{n}')"])
def test_a_place_that_is_not_reached(test: str, expected: str, failure: str) -> None:
    assert verdict("n: int", "int", "r > 0", f"if n > 0:\n        return 1\n    if {test}:\n        return 2\n    {failure}") == expected
