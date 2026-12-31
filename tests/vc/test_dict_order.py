"""Comprehensions over a dictionary that keep its keys: the order of iteration, and the dictionary itself."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = "# sibon: 2027\nfrom sibon import SPEC, ensures, lemma, requires\n\n\n"


def verdict(claim: str, params: str = "d: dict[int, str], n: int", given: str = "True") -> str:
    src = SourceFile("program.py", HEADER + f"""\
@lemma
def f({params}) -> None:
    if SPEC:
        requires({given})
        ensures({claim})
""")
    assert not check(src)
    [report] = prove(src, {"f"})
    return report.verdict


@pytest.mark.parametrize("claim", [
    "list({k: v for k, v in d.items()}) == list(d)",
    "list({k: d[k] for k in d}.values()) == list(d.values())",
    "list({k: 'x' if k == n else v for k, v in d.items()}) == list(d)",
    "list({k: v for k, v in d.items() if k > n}) == [k for k in d if k > n]",
    "list({k: v + 'x' for k, v in d.items() if len(v) > 1}.values()) == [v + 'x' for v in d.values() if len(v) > 1]",
    "list({k: n for k in d}) == list(d)",
    "[v for k, v in {k: v for k, v in d.items()}.items() if k > 0] == [v for k, v in d.items() if k > 0]",
])
def test_the_order_is_kept(claim: str) -> None:
    assert verdict(claim) == "proved"


def test_a_changed_value_and_a_comprehension_agree() -> None:
    assert verdict("list(d | {n: 'x'}) == list({k: 'x' if k == n else v for k, v in d.items()})", given="n in d") == "proved"


@pytest.mark.parametrize("claim", [
    "list({k + n: v for k, v in d.items()}) == list(d)",
    "list({n - k: v for k, v in d.items()}) == list(d)",
    "list({k: v for k, v in d.items() if k > n}) == list(d)",
    "list({n: v for k, v in d.items()}) == list(d)",
    "list({k: 'x' for k, v in d.items()}.values()) == list(d.values())",
    "list(d | {n: 'x'}) == list(d)",
])
def test_other_orders_are_not_claimed(claim: str) -> None:
    assert verdict(claim) == "refuted"


def test_the_values_as_keys() -> None:
    claims = {"list({v: k for k, v in d.items()}) == list(d.values())": "refuted", "len({v: k for k, v in d.items()}) <= len(d)": "proved"}
    assert {c: verdict(c, "d: dict[int, int]") for c in claims} == claims


def test_equal_dictionaries_can_differ_in_order() -> None:
    assert verdict("list(d) == list(e)", "d: dict[int, int], e: dict[int, int]", "d == e") == "refuted"
