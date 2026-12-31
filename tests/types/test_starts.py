"""Variables that start empty and fields without an annotation."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.types.check import check_types
from sibon.tool.types.ty import show

HEADER = """\
# sibon: 2027
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from heapq import heappush

from sibon import SPEC, Mut, ensures


@dataclass(frozen=True)
class Item:
    name: str
    size: int


@dataclass
class Node:
    n: int


def pick[T](xs: Sequence[T], other: T) -> T:
    return xs[0] if len(xs) > 0 else other


def fill(xs: Mut[list[int]]) -> None:
    xs.append(1)


def total(xs: Sequence[int]) -> int:
    return sum(xs)


"""


def types(body: str) -> dict[str, str]:
    """The types of the variables of `f`."""
    lines = "".join(f"    {line}\n" for line in body.splitlines())
    src = SourceFile("program.py", f"{HEADER}def f(xs: list[int], items: list[Item], words: tuple[str, ...], n: int) -> None:\n{lines}")
    assert [d.render() for d in check(src)] == []
    return {name: show(ty) for name, ty in check_types(src).local_types["f"].items() if name not in ("xs", "items", "words", "n")}


@pytest.mark.parametrize(("body", "expected"), [
    ("a = []\na.append(1)", {"a": "list[int]"}),
    ("a = []\na.extend(words)", {"a": "list[str]"}),
    ("a = []\na.insert(0, 'x')", {"a": "list[str]"}),
    ("a = []\na += xs", {"a": "list[int]"}),
    ("a = []\na[0:0] = xs", {"a": "list[int]"}),
    ("a = []\nheappush(a, (1, 'x'))", {"a": "list[tuple[int, str]]"}),
    ("a = []\na.append((n, None))\na.append((n, 'x'))", {"a": "list[tuple[int, str | None]]"}),
    ("a = []\na = [1]", {"a": "list[int]"}),
    ("a = ()\na += ('x',)", {"a": "tuple[str, ...]"}),
    ("a = set()\na.add(n)", {"a": "set[int]"}),
    ("a = set()\na |= {'x'}", {"a": "set[str]"}),
    ("a = set()\na.update(xs)", {"a": "set[int]"}),
    ("a = deque()\na.appendleft('x')", {"a": "list[str]"}),                    # for the later stages
    ("a = {}\na['x'] = 1", {"a": "dict[str, int]"}),
    ("a = {}\na['x'] = a.get('x', 0) + 1", {"a": "dict[str, int]"}),
    ("a = {}\na.setdefault(n, []).append('x')", {"a": "dict[int, list[str]]"}),
    ("a = {}\na[n] = []\na[n].append('x')", {"a": "dict[int, list[str]]"}),
    ("a = {}\na[n] = set()\na[n].add('x')", {"a": "dict[int, set[str]]"}),
    ("a = None\nif n > 0:\n    a = 'x'", {"a": "str | None"}),
    ("a = None\nfor x in xs:\n    if a is None or x > a:\n        a = x", {"a": "int | None"}),
    ("a, b = None, 0\nfor x in xs:\n    a, b = x, b + 1", {"a": "int | None", "b": "int"}),
    ("a = []\nb = []\nb.append(1)\na.append(b)", {"a": "list[list[int]]", "b": "list[int]"}),
    ("a = []\nb = total(a)", {"a": "list[int]", "b": "int"}),
    ("a = []\nfill(a)", {"a": "list[int]"}),
    ("a = []\na.append(pick(xs, n))", {"a": "list[int]"}),
    ("a = None\nfor item in items:\n    a = item\nb = [] if a is None else [a.size]", {"a": "Item | None", "b": "list[int]"}),
])
def test_what_the_uses_show(body: str, expected: dict[str, str]) -> None:
    assert types(body) == expected


@pytest.mark.parametrize(("body", "code"), [
    ("a = []\nb = len(a)", "C408"),
    ("a = None", "C408"),
    ("a = []\na.append([])", "C408"),
    ("a = []\na.append(1)\na.append('x')", "C408"),
    ("a = []\na.append(1)\nb = a[0] + 'x'", "S419"),
    ("a = None\nif n > 0:\n    a = 1\nb = a + 1", "S419"),
    ("a = []\na.append(1)\na = ['x']", "C408"),
])
def test_what_is_still_reported(body: str, code: str) -> None:
    lines = "".join(f"    {line}\n" for line in body.splitlines())
    assert code in [d.code for d in check(SourceFile("program.py", f"{HEADER}def f(n: int) -> None:\n{lines}"))]


def test_the_trial_leaves_nothing_behind() -> None:
    """`pick` is checked for the types of the call, although a trial has seen it too."""
    source = HEADER + """\
def plus[T](x: T) -> T:
    return x + 1


def f() -> int:
    a = []
    a.append(plus("x"))
    return len(a)
"""
    assert [d.code for d in check(SourceFile("program.py", source))] == ["S419"]


def test_the_types_reach_the_proofs() -> None:
    source = HEADER + """\
def evens(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == [x for x in xs if x % 2 == 0])
    out = []
    for x in xs:
        if x % 2 == 0:
            out.append(x)
    return out


def largest(xs: list[int]) -> int | None:
    if SPEC:
        ensures(lambda r: (r is None) == (len(xs) == 0) and (r is None or all(x <= r for x in xs)))
    best = None
    for x in xs:
        if best is None or x > best:
            best = x
    return best


def smallest(xs: list[int]) -> int | None:
    if SPEC:
        ensures(lambda r: r is None or all(x >= r for x in xs))
    best = None
    for x in xs:
        if best is None or x > best:
            best = x
    return best
"""
    src = SourceFile("program.py", source)
    assert not check(src)
    found = {r.function: r.verdict for r in prove(src)}
    assert (found["evens"], found["largest"], found["smallest"]) == ("proved", "proved", "refuted")


FIELDS = [("n", "int"), ("[n]", "list[int]"), ("[0] * n", "list[int]"), ("[(0, n), (n, 1)]", "list[tuple[int, int]]"), ("(n, text)", "tuple[int, str]"),
          ("{text: n}", "dict[str, int]"), ("{n}", "set[int]"), ("n * 2 + 1", "int"), ("text + '.'", "str"), ("n if n > 3 else 3", "int"),
          ("list(xs)", "list[int]"), ("list(text)", "list[str]"), ("list(reversed(text))", "list[str]"), ("sorted(xs)", "list[int]"),
          ("tuple(xs)", "tuple[int, ...]"), ("set(pairs)", "set[tuple[int, str]]"), ("deque(pairs)", "list[tuple[int, str]]"), ("list(range(n))", "list[int]"),
          ("own.copy()", "list[str]"), ("self.first", "int"), ("[self.first, n]", "list[int]")]


@pytest.mark.parametrize(("value", "expected"), FIELDS)
def test_fields(value: str, expected: str) -> None:
    source = f"""{HEADER}class Box:
    def __init__(self, n: int, text: str, xs: Sequence[int], pairs: tuple[tuple[int, str], ...], own: list[str]) -> None:
        self.first = n
        self.x = {value}
"""
    src = SourceFile("program.py", source)
    assert [d.render() for d in check(src)] == []
    assert show(check_types(src).module.records["Box"].fields[1].ty) == expected


@pytest.mark.parametrize("value", ["[]", "None", "[n, text]", "[[]]", "pairs[0]", "sum(xs)", "n + text", "dict(pairs)", "[] * n", "{}"])
def test_fields_that_need_an_annotation(value: str) -> None:
    source = f"""{HEADER}class Box:
    def __init__(self, n: int, text: str, xs: Sequence[int], pairs: tuple[tuple[int, str], ...]) -> None:
        self.x = {value}
"""
    assert [d.code for d in check(SourceFile("program.py", source))] == ["S129"]
