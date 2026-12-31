"""`same(a, b)`: equal, with the keys of dictionaries in the same order."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from dataclasses import dataclass

from sibon import SPEC, ensures, lemma, mutating, old, requires, same


@dataclass(slots=True)
class Shelf:
    name: str
    books: dict[str, list[int]]


class Box:
    def __init__(self) -> None:
        self.items: dict[str, int] = {}

    @mutating
    def put(self, key: str) -> None:
        self.items[key] = 1


"""


def reports(body: str) -> dict[str, tuple[str, str]]:
    src = SourceFile("program.py", HEADER + body)
    assert not check(src)
    return {r.function: (r.verdict, "".join(o.example.what for o in r.open if o.example is not None)) for r in prove(src) if r.function.startswith("f")}


def lemma(params: str, given: str, claim: str) -> str:
    return reports(f"@lemma\ndef f({params}) -> None:\n    if SPEC:\n        requires({given})\n        ensures({claim})\n")["f"][0]


@pytest.mark.parametrize("params, given, claim, verdict", [
    ("a: dict[int, int], b: dict[int, int]", "a == b", "same(a, b)", "refuted"),
    ("a: dict[int, int], b: dict[int, int]", "a == b and list(a) == list(b)", "same(a, b)", "proved"),
    ("a: dict[int, int], b: dict[int, int]", "same(a, b)", "a == b and list(a) == list(b) and list(a.values()) == list(b.values())", "proved"),
    ("a: list[int], b: list[int]", "a == b", "same(a, b)", "proved"),
    ("a: list[dict[int, int]], b: list[dict[int, int]], i: int", "same(a, b) and 0 <= i < len(a)", "list(a[i]) == list(b[i])", "proved"),
    ("a: set[int], b: set[int]", "a == b", "same(a, b)", "proved"),
    ("a: Shelf, b: Shelf", "a == b", "same(a, b)", "refuted"),
    ("a: Shelf, b: Shelf, k: str", "same(a, b) and k in a.books", "k in b.books and a.books[k] == b.books[k] and a.name == b.name", "proved"),
    ("a: Shelf, b: Shelf, c: Shelf", "same(a, b) and same(b, c)", "same(a, c)", "proved"),
    ("a: Box, b: Box", "same(a, b)", "same(b, a)", "proved"),
])
def test_what_it_means(params: str, given: str, claim: str, verdict: str) -> None:
    assert lemma(params, given, claim) == verdict


def test_the_runs_know_it_too() -> None:
    found = reports("""\
def fresh(keys: list[str]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: same(r, {k: 0 for k in keys}))
    return {k: 0 for k in sorted(set(keys))}


def fits(box: Box, key: str) -> bool:
    if SPEC:
        ensures(lambda r: r == same(box, box))
    return key in box.items or key not in box.items
""")
    assert found["fresh"][0] == "refuted" and found["fits"][0] == "proved"


@pytest.mark.parametrize("claim, code", [("same(n)", "S415"), ("same(n, 'a')", "S411")])
def test_wrong_uses(claim: str, code: str) -> None:
    src = SourceFile("program.py", HEADER + f"def f(n: int) -> None:\n    if SPEC:\n        requires({claim})\n")
    assert [d.code for d in check(src)] == [code]


def test_a_program_can_have_a_function_of_that_name() -> None:
    own = "# sibon: 2027\nfrom sibon import {}SPEC, ensures\n\n\ndef same(a: int, b: int) -> bool:\n    return a == b\n\n\n" \
          "def f(x: int) -> bool:\n    if SPEC:\n        ensures(lambda r: r and same(x, x))\n    return same(x, x)\n"
    src = SourceFile("program.py", own.format(""))
    assert not check(src) and {r.verdict for r in prove(src)} == {"proved"}
    assert "S109" in {d.code for d in check(SourceFile("program.py", own.format("same, ")))}
