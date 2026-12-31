"""The functions of `bisect`, and lists that stay in order."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from bisect import bisect, bisect_left, bisect_right, insort, insort_left
from bisect import insort_right as put
from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, invariant, mutating, old, requires


@dataclass(frozen=True, slots=True)
class Item:
    name: str
    size: int


"""


def verdicts(body: str) -> dict[str, str]:
    src = SourceFile("program.py", HEADER + body)
    assert not check(src)
    return {r.function: r.verdict for r in prove(src) if r.function != "<module>"}


def codes(body: str) -> list[tuple[str, str]]:
    return [(d.code, d.message) for d in check(SourceFile("program.py", HEADER + body))]


def function(params: str, given: str, claims: list[str], body: str, result: str = "None") -> str:
    clauses = "".join(f"        ensures({c})\n" for c in claims)
    return f"def f({params}) -> {result}:\n    if SPEC:\n        requires({given})\n{clauses}    {body}\n"


@pytest.mark.parametrize(("element", "ty"), [("x", "int"), ("x", "str"), ("(x, y)", "tuple[int, str]"), ("(x, y)", "tuple[int, tuple[str, int]]")])
@pytest.mark.parametrize("call", ["insort", "insort_left", "put"])
def test_a_list_stays_in_order(call: str, element: str, ty: str) -> None:
    params = f"xs: Mut[list[{ty}]], x: {ty}"
    claims = ["xs == sorted(xs)", "len(xs) == len(old(xs)) + 1", "x in xs", "all(y in xs for y in old(xs))"]
    assert verdicts(function(params, "xs == sorted(xs)", claims, f"{call}(xs, x)")) == {"f": "proved"}


@pytest.mark.parametrize("ty", ["int", "str", "tuple[int, str]"])
def test_inserting_is_sorting(ty: str) -> None:
    params = f"xs: Mut[list[{ty}]], x: {ty}"
    assert verdicts(function(params, "xs == sorted(xs)", ["xs == sorted(old(xs) + [x])"], "insort(xs, x)")) == {"f": "proved"}


def test_the_order_of_the_list_is_needed() -> None:
    text = HEADER + function("xs: Mut[list[int]], x: int", "True", ["xs == sorted(old(xs) + [x])"], "insort(xs, x)")
    [report] = [r for r in prove(SourceFile("program.py", text)) if r.function == "f"]
    [goal] = report.open
    assert report.verdict == "refuted" and goal.example is not None


@pytest.mark.parametrize(("finds", "verdict"), [("bisect_left", "proved"), ("bisect_right", "refuted"), ("bisect", "refuted")])
def test_search(finds: str, verdict: str) -> None:
    body = f"i = {finds}(xs, x)\n    return i < len(xs) and xs[i] == x"
    assert verdicts(function("xs: tuple[int, ...], x: int", "xs == tuple(sorted(xs))", ["lambda r: r == (x in xs)"], body, "bool")) == {"f": verdict}


@pytest.mark.parametrize(("finds", "low", "high", "verdict"), [("bisect_left", "<", ">=", "proved"), ("bisect_right", "<", ">=", "proved"),
                                                            ("bisect_right", "<=", ">", "refuted")])
def test_the_first_elements_of_a_tuple(finds: str, low: str, high: str, verdict: str) -> None:
    """`(3,)` comes before every `(3, name)`."""
    claims = [f"lambda r: all(row[0] {low} x for row in rows[:r]) and all(row[0] {high} x for row in rows[r:])"]
    assert verdicts(function("rows: list[tuple[int, str]], x: int", "rows == sorted(rows)", claims, f"return {finds}(rows, (x,))", "int")) == {"f": verdict}
    claims = ["lambda r: r == (x <= y)"]
    assert verdicts(function("x: int, y: int, s: str", "True", claims, "return (x,) < (y, s) and not (y, s) <= (x,)", "bool")) == {"f": "proved"}


def test_the_place_in_a_list_that_is_in_no_order() -> None:
    """Python looks at some elements only, and what it finds fits between its neighbours."""
    claims = ["lambda r: 0 <= r <= len(xs)", "lambda r: r == 0 or xs[r - 1] <= x", "lambda r: r == len(xs) or x < xs[r]"]
    assert verdicts(function("xs: list[int], x: int", "True", claims, "return bisect_right(xs, x)", "int")) == {"f": "proved"}
    claims = ["lambda r: all(y <= x for y in xs[:r])"]
    assert verdicts(function("xs: list[int], x: int", "True", claims, "return bisect_right(xs, x)", "int")) == {"f": "refuted"}


@pytest.mark.parametrize("row", ["rows[k]", "rows.setdefault(k, [])"])
def test_rows_of_a_dictionary(row: str) -> None:
    given = "all(rows[k] == sorted(rows[k]) for k in rows)" + (" and k in rows" if row == "rows[k]" else "")
    claims = ["all(rows[k] == sorted(rows[k]) for k in rows)", "n in rows[k]"]
    assert verdicts(function("rows: Mut[dict[str, list[int]]], k: str, n: int", given, claims, f"insort({row}, n)")) == {"f": "proved"}


def test_a_row_that_a_defaultdict_makes() -> None:
    assert verdicts('''\
class Plan:
    def __init__(self) -> None:
        self.rows: defaultdict[str, list[tuple[int, str]]] = defaultdict(list)

    @invariant
    def in_order(self) -> bool:
        return all(row == sorted(row) for row in self.rows.values())

    @mutating
    def add(self, who: str, at: int, what: str) -> None:
        insort(self.rows[who], (at, what))
''') == {"Plan.__init__": "proved", "Plan.in_order": "proved", "Plan.add": "proved"}


@pytest.mark.parametrize("change", ["insort(self.rows[self.size], 1)", "insort(self.rows.setdefault(self.size, []), 1)", "self.rows.setdefault(self.size, []).append(1)"])
def test_the_key_of_a_row_is_evaluated_once(change: str) -> None:
    """The row changes `self.size`."""
    assert verdicts(f"""\
class Plan:
    def __init__(self) -> None:
        self.rows: defaultdict[int, list[int]] = defaultdict(list)

    @property
    def size(self) -> int:
        return len(self.rows)

    @mutating
    def add(self) -> None:
        if SPEC:
            ensures(old(self.size) in self.rows and len(self.rows) <= len(old(self.rows)) + 1)
        {change}
""") == {"Plan.__init__": "proved", "Plan.size": "proved", "Plan.add": "proved"}


def test_a_parameter_with_the_name_of_a_function() -> None:
    assert verdicts("""\
def f(insort: Callable[[list[int], int], None], xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures(len(xs) == len(old(xs)) + 1)
    insort(xs, 1)
""") == {"f": "refuted"}


def test_a_variable_with_a_name_like_sorted() -> None:
    assert verdicts(function("sortedlist: list[int]", "True", ["lambda r: r == (len(sortedlist) == 0)"], "return sortedlist == []", "bool")) == {"f": "proved"}


def test_times_that_do_not_overlap() -> None:
    apart = "all(a < b for a, b in rows) and all(rows[i][1] <= rows[i + 1][0] for i in range(len(rows) - 1))"
    body = """i = bisect_left(rows, (start, end))
    if i > 0 and rows[i - 1][1] > start or i < len(rows) and rows[i][0] < end:
        return False
    rows.insert(i, (start, end))
    return True"""
    params = "rows: Mut[list[tuple[int, int]]], start: int, end: int"
    assert verdicts(function(params, f"start < end and {apart}", [apart], body, "bool")) == {"f": "proved"}


@pytest.mark.parametrize(("change", "verdict"), [("xs.append(x)", "refuted"), ("xs.pop()", "proved"), ("xs.sort(key=lambda i: i.size)", "proved"),
                                                 ("xs.sort(key=lambda i: -i.size)", "refuted"), ("xs.sort(key=lambda i: i.size, reverse=True)", "refuted")])
def test_order_by_a_key(change: str, verdict: str) -> None:
    order = "xs == sorted(xs, key=lambda i: i.size)"
    assert verdicts(function("xs: Mut[list[Item]], x: Item", f"{order} and len(xs) > 0", [order], change)) == {"f": verdict}


@pytest.mark.parametrize(("body", "code", "message"), [
    ("insort(xs, xs[0] - xs.pop())", "S416", "`pop` changes its argument, but Python evaluates something else of this statement before it; "
                                     "give the call a statement of its own"),
    ("y = [insort(xs, x) for x in (1, 2)]", "S416", "`insort` changes its argument, but Python evaluates something else of this statement before it; "
                                                    "give the call a statement of its own"),
    ("insort([1], 1)", "S415", "`insort` changes its first argument, which must be a variable, a field or an element of one"),
    ("insort(xs, 'a')", "S410", "expected `int`, got `str`"),
    ("bisect_left({1: 2}, 1)", "S410", "`bisect_left` needs a list or a tuple, not `dict[int, int]`"),
    ("i = bisect_left([Item('a', 1)], Item('a', 1))", "S412", "`Item` has no order; give a `key` whose result is `int`, `str` or a fixed tuple of them"),
    ("i = bisect_left(xs, 1, 0)", "S415", "`bisect_left` takes 2 positional arguments, not 3"),
])
def test_what_is_not_in_the_subset(body: str, code: str, message: str) -> None:
    assert (code, message) in codes(f"def f(xs: Mut[list[int]]) -> None:\n    {body}\n")


def test_a_list_that_belongs_to_the_caller() -> None:
    [(code, message)] = codes("def f(xs: list[int]) -> None:\n    insort(xs, 1)\n")
    assert code == "S505" and "Mut" in message


def test_a_program_can_have_its_own_insort() -> None:
    src = SourceFile("program.py", "# sibon: 2027\ndef insort(xs: tuple[int, ...], x: int) -> int:\n    return len(xs) + x\n\n\n"
                                   "def f(xs: tuple[int, ...]) -> None:\n    _ = insort(xs, 1)\n")
    assert not check(src) and {r.verdict for r in prove(src)} == {"proved"}
