"""`del xs[a:b]` and `xs[a:b] = ys`."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from collections import deque

from sibon import SPEC, Mut, ensures, implements, invariant, mutating, old, requires


"""


def verdicts(body: str) -> dict[str, str]:
    src = SourceFile("program.py", HEADER + body)
    assert not check(src)
    return {r.function: r.verdict for r in prove(src) if r.function != "<module>"}


def codes(body: str) -> list[tuple[str, str]]:
    return [(d.code, d.message) for d in check(SourceFile("program.py", HEADER + body))]


def function(change: str, ensured: str, required: str) -> str:
    return (f"def f(xs: Mut[list[int]], ys: list[int], a: int, b: int) -> None:\n    if SPEC:\n        requires({required})\n"
            f"        ensures({ensured})\n    {change}\n")


@pytest.mark.parametrize(("change", "ensured", "required"), [
    ("del xs[a:b]", "xs == old(xs)[:a] + old(xs)[b:] and len(xs) == len(old(xs)) - (b - a)", "0 <= a <= b <= len(xs)"),
    ("del xs[a:b]", "sum(xs) == sum(old(xs)) - sum(old(xs)[a:b])", "0 <= a <= b <= len(xs)"),
    ("del xs[a:b]", "xs == old(xs)", "0 <= b <= a"),
    ("del xs[:a]", "xs == old(xs)[a:]", "True"),
    ("del xs[-a:]", "xs == old(xs)[:len(old(xs)) - a]", "0 < a <= len(xs)"),
    ("del xs[:]", "xs == []", "True"),
    ("xs[a:b] = ys", "xs == old(xs)[:a] + ys + old(xs)[b:]", "0 <= a <= b"),
    ("xs[a:b] = ys", "len(xs) == len(old(xs)) + len(ys)", "0 <= b < a <= len(xs)"),
    ("xs[a:a] = [y for y in ys if y > 0]", "all(y in xs for y in ys if y > 0)", "0 <= a <= len(xs)"),
    ("xs[:] = reversed(ys)", "len(xs) == len(ys)", "True"),
    ("xs[len(xs):] = range(a)", "len(xs) == len(old(xs)) + a", "a >= 0"),
])
def test_what_is_known(change: str, ensured: str, required: str) -> None:
    assert verdicts(function(change, ensured, required)) == {"f": "proved"}


@pytest.mark.parametrize(("change", "ensured", "required"), [
    ("del xs[-a:]", "xs == old(xs)[:len(old(xs)) - a]", "0 <= a <= len(xs)"),                    # `xs[-0:]` is all of it
    ("del xs[a:b]", "len(xs) == len(old(xs)) - (b - a)", "0 <= a <= b"),
    ("xs[a:b] = ys", "xs == old(xs)[:a] + ys + old(xs)[b:]", "0 <= b < a"),
    ("xs[a:b] = ys", "len(xs) == len(old(xs))", "0 <= a <= b <= len(xs)"),
])
def test_what_is_wrong(change: str, ensured: str, required: str) -> None:
    assert verdicts(function(change, ensured, required)) == {"f": "refuted"}


def test_rows_and_fields() -> None:
    assert verdicts("""\
def rows(table: Mut[dict[str, list[int]]], k: str, n: int) -> None:
    if SPEC:
        requires(k in table and 0 <= n <= len(table[k]))
        ensures(table[k] == [n, len(table)] + old(table)[k][n:])
    table[k][:n] = [n, len(table)]


def text(xs: Mut[list[str]], s: str) -> None:
    if SPEC:
        ensures(len(xs) == len(old(xs)) + 2 * len(s))
    xs[1:1] = s
    xs.extend(s)


class Log:
    def __init__(self) -> None:
        self.lines: list[str] = []

    @mutating
    def trim(self, n: int) -> None:
        if SPEC:
            requires(n >= 0)
            ensures(len(self.lines) <= n and self.lines == old(self.lines)[len(old(self.lines)) - len(self.lines):])
        del self.lines[:max(0, len(self.lines) - n)]
""") == {"rows": "proved", "text": "proved", "Log.__init__": "proved", "Log.trim": "proved"}


def test_the_new_elements_are_evaluated_first() -> None:
    assert verdicts("""\
def f(rows: Mut[dict[int, list[int]]], xs: list[int]) -> int:
    if SPEC:
        requires(len(xs) == 0 and len(rows) == 0)
        ensures(lambda r: r == 1)
    try:
        rows[0][:] = [xs[0]]
    except IndexError:
        return 1
    except KeyError:
        return 2
    return 3
""") == {"f": "proved"}


def test_a_model_can_change_a_slice() -> None:
    assert {*verdicts("""\
class Stack:
    def __init__(self) -> None:
        self.items: list[int] = []

    @mutating
    def put(self, xs: tuple[int, ...]) -> None:
        self.items = list(xs) + self.items

    @mutating
    def drop(self, n: int) -> None:
        if not 0 <= n <= len(self.items):
            raise IndexError(n, len(self.items))
        self.items = self.items[n:]


@implements(Stack)
class Other:
    def __init__(self) -> None:
        self.items: list[int] = []

    def stack(self) -> Stack:
        stack = Stack()
        stack.items = self.items.copy()
        return stack

    @mutating
    def put(self, xs: tuple[int, ...]) -> None:
        self.items[:0] = xs

    @mutating
    def drop(self, n: int) -> None:
        if n < 0 or n > len(self.items):
            raise IndexError(n)
        del self.items[:n]
""").values()} == {"proved"}


@pytest.mark.parametrize(("line", "code", "message"), [
    ("del d[1:]", "S419", "slices of `deque[int]` cannot change; this is for lists"),
    ("del t[1:]", "S419", "slices of `tuple[int, ...]` cannot change; this is for lists"),
    ("xs[1:] = ['a']", "S410", "expected `int`, got `str`"),
    ("xs[1:] = 5", "S410", "`int` cannot be iterated"),
    ("del xs[::2]", "D305", "only `[::-1]` can have a step"),
    ("del xs[o:]", "S410", "expected `int`, got `int | None`; it may be None here, test `is not None` first"),
    ("del [1, 2][1:]", "S415", "a slice can change only in a variable, a field or an element of one"),
    ("rows[1:] = rows[:1]", "S425", "this copies references to the mutable elements of `list[list[int]]`, so two containers would share them; "
                                    "use `clone(...)`, or build new elements"),
])
def test_what_is_not_in_the_subset(line: str, code: str, message: str) -> None:
    params = "xs: Mut[list[int]], d: Mut[deque[int]], t: tuple[int, ...], rows: Mut[list[list[int]]], o: int | None"
    assert (code, message) in codes(f"def f({params}) -> None:\n    {line}\n")
