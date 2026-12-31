"""Statements that read variables before a call that changes something."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from sibon import SPEC, Mut, ensures, mutating, old, requires


class Box:
    def __init__(self) -> None:
        self.items: list[int] = []
        self.rows: list[list[int]] = [[]]

    @mutating
    def take(self) -> int:
        self.items = []
        return 1


def less(a: int, b: int) -> None:
    return None


"""


def codes(line: str) -> list[str]:
    body = f"def f(a: Mut[list[int]], b: Mut[list[int]], n: int, box: Mut[Box]) -> None:\n    {line}\n"
    return [d.code for d in check(SourceFile("program.py", HEADER + body))]


@pytest.mark.parametrize("line", ["a.append(b.pop())", "a.insert(0, b.pop())", "n += b.pop()", "c = [n, b.pop()]", "n = n - b.pop()", "n = a[b.pop()]",
                                  "n = max(n, 1, b.pop())", "box.items.append(b.pop())", "a.append(box.take())", "less(n, box.take())"])
def test_variables_come_first(line: str) -> None:
    assert codes(line) == []


@pytest.mark.parametrize("line", ["box.items.append(box.take())", "n = a[0] + b.pop()", "n = len(a) + b.pop()", "a[0] += b.pop()",
                                  "n = len(box.items) + box.take()", "box.rows[0].append(b.pop())"])
def test_other_things_do_not(line: str) -> None:
    assert codes(line) == ["S416"]


def test_the_order_is_the_one_of_python() -> None:
    src = SourceFile("program.py", HEADER + """\
def f(a: Mut[list[int]], n: int) -> tuple[int, int]:
    if SPEC:
        requires(len(a) > 1)
        ensures(lambda r: r == (n + old(a)[-1], n - old(a)[-2]))
    x = n + a.pop()
    return x, n - a.pop()


def g(a: Mut[list[int]]) -> None:
    if SPEC:
        requires(len(a) > 0)
        ensures(a == old(a)[1:] + [old(a)[0]])
    a.append(a.pop(0))


def h(a: Mut[list[int]]) -> list[int]:
    if SPEC:
        requires(len(a) > 1)
        ensures(lambda r: r == [len(old(a)) - 1, old(a)[-1]])
    return pair(a, a.pop())


def pair(a: list[int], n: int) -> list[int]:
    if SPEC:
        ensures(lambda r: r == [len(a), n])
    return [len(a), n]
""")
    assert not check(src)
    found = {r.function: r.verdict for r in prove(src)}
    assert {name: found[name] for name in ("f", "g", "h", "pair")} == dict.fromkeys(("f", "g", "h", "pair"), "proved")
