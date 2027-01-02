"""The borrow stage. Each rule has programs that it rejects and close variants that it accepts."""
from __future__ import annotations

import textwrap

import pytest

from sibon.tool.bir import ir
from sibon.tool.bir.borrow import Disjoint, check_borrows, overlap
from sibon.tool.bir.lower import lower_module
from sibon.tool.cli import fix_text
from sibon.tool.rules import RULES
from sibon.tool.source import SourceFile
from sibon.tool.stages import check
from sibon.tool.surface.subset import check_source
from sibon.tool.types.check import check_types

PRELUDE = """\
# sibon: 2027
from __future__ import annotations
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

from sibon import SPEC, Mut, Own, clone, invariant, mutating, old, raises
from sibon.aio import gather, gather_all


@dataclass(slots=True)
class Pair:
    left: list[int]
    right: list[int]

    @mutating
    def add(self, x: int) -> None:
        self.left.append(x)


def push(xs: Mut[list[int]], x: int) -> int:
    xs.append(x)
    return len(xs)


def drain(xs: Own[list[int]]) -> int:
    n = len(xs)
    xs.clear()
    return n


def renew(xs: Own[list[int]]) -> list[int]:
    if SPEC:
        raises(ValueError, len(xs) == 0)
    if len(xs) == 0:
        raise ValueError
    return xs


def tidy(xs: Own[list[int]]) -> list[int]:
    return xs


def both(a: Mut[list[int]], b: Mut[list[int]]) -> None:
    a.append(1)
    b.append(2)


def mix(xs: Mut[list[int]], ys: list[int]) -> int:
    xs.append(1)
    return len(ys)


def use(xs: Mut[list[int]], g: Callable[[int], int]) -> int:
    xs.append(1)
    return g(1)


def read(xs: list[int], n: int) -> int:
    return len(xs) + n


def app(g: Callable[[int], int], n: int) -> int:
    return g(n)


async def add(xs: Mut[list[int]], x: int) -> None:
    xs.append(x)


async def size(xs: list[int]) -> int:
    return len(xs)


async def keep(xs: Own[list[int]]) -> int:
    return len(xs)


"""


def module(body: str) -> SourceFile:
    return SourceFile("t.py", PRELUDE + textwrap.dedent(body).strip("\n") + "\n")


def obligations(body: str) -> list[Disjoint]:
    src = module(body)
    assert check_source(src) == []
    typed = check_types(src)
    assert typed.diagnostics == ()
    diagnostics, found = check_borrows(src, lower_module(src, typed).values())
    assert diagnostics == []
    return found


def f(params: str, *lines: str, result: str = "int") -> str:
    return f"def f({params}) -> {result}:\n" + "".join(f"    {line}\n" for line in lines)


GRID = "grid: Mut[list[list[int]]]"
OWN = "xs: Own[list[int]]"

# (code, rejected, accepted)
SHELF = """\
class Shelf:
    def __init__(self) -> None:
        self.books: list[str] = []
        self.full = False

    def _put(self, book: str) -> None:
        self.books.append(book)

    def add(self, book: str) -> None:
        if book == "":
            self.books.clear()
        else:
            self._put(book)
        self.full = len(self.books) > 9

    def size(self) -> int:
        return len(self.books)
"""
PAIRS: list[tuple[str, str, str]] = [
    ("S501", "async " + f(OWN, "n = await keep(xs)", "return n + len(xs)"), "async " + f(OWN, "n = len(xs)", "m = await keep(xs)", "return n + m")),
    ("S503", "async " + f("xs: Mut[list[int]]", "await gather(add(xs, 1), add(xs, 2))", "return 0"),
     "async " + f("xs: Mut[list[int]], ys: Mut[list[int]]", "await gather(add(xs, 1), add(ys, len(xs)))", "return 0")),
    ("S503", "async " + f("xs: Mut[list[int]]", "await gather(add(xs, 1), gather(size([1]), size(xs)))", "return 0"),
     "async " + f("xs: Mut[list[int]]", "await gather(add(xs, 1), gather(size([1]), size([2])))", "return 0")),
    ("S503", "async " + f(GRID, "await gather(add(grid[0], 1), gather_all(size(r) for r in grid))", "return 0"),
     "async " + f(f"{GRID}, ys: Mut[list[int]]", "await gather(add(ys, 1), gather_all(size(r) for r in grid))", "return 0")),
    ("S503", "async " + f(OWN, "await gather(keep(xs), size(xs))", "return 0"), "async " + f(OWN, "await gather(size(xs), size(xs))", "return 0")),
    ("S501", f(OWN, "ys = xs", "return len(xs) + len(ys)"), f(OWN, "ys = clone(xs)", "return len(xs) + len(ys)")),
    ("S501", f(OWN, "n = drain(xs)", "return n + len(xs)"), f(OWN, "n = len(xs)", "return n + drain(xs)")),
    ("S501", f(f"{OWN}, c: bool", "if c:", "    _ = drain(xs)", "return len(xs)"),
     f(f"{OWN}, c: bool", "if c:", "    _ = drain(xs)", "    xs = [1]", "return len(xs)")),
    ("S501", f(OWN, "n = 0", "for _ in range(2):", "    n += drain(xs)", "return n"),
     f(OWN, "n = 0", "for _ in range(2):", "    n += drain(xs)", "    xs = []", "return n")),
    ("S501", f(OWN, "return read(xs, drain(xs))"), f(OWN, "return drain(xs) + read([1], 2)")),
    ("S501", f(OWN, "try:", "    n = drain(xs)", "    n = n // 0", "except ZeroDivisionError:", "    n = len(xs)", "return n"),
     f(OWN, "try:", "    n = len(xs) // 0", "    n = drain(xs)", "except ZeroDivisionError:", "    n = 0", "return n")),
    ("S501", f(OWN, "ns = [drain(xs) for _ in range(2)]", "return len(ns)"), f("", "ns = [drain([i]) for i in range(2)]", "return len(ns)")),
    ("S501", f(OWN, "out: list[list[int]] = []", "out.append(xs)", "xs.append(1)", "return len(out)"),
     f(OWN, "out: list[list[int]] = []", "xs.append(1)", "out.append(xs)", "return len(out)")),
    ("S501", f(OWN, "for x in (1, 2):", "    if SPEC:", "        invariant(len(xs) >= 0)", "    if x > 1:", "        ys = xs",
               "        return len(ys)", "    _ = drain(xs)", "return 0"),
     f(OWN, "for x in (1, 2):", "    if SPEC:", "        invariant(len(xs) >= 0)", "    if x > 1:", "        ys = xs",
       "        return len(ys)", "return 0")),
    ("S501", f(OWN, "try:", "    xs = renew(xs)", "except ValueError:", "    return len(xs)", "return 0"),
     f(OWN, "try:", "    xs = tidy(xs)", "    return 1 // len(xs)", "except ZeroDivisionError:", "    return len(xs)")),
    ("S502", f("p: Mut[Pair]", "for x in p.left:", "    p.add(x)", "return 0"),
     f("p: Mut[Pair]", "for x in p.right:", "    p.left.append(x)", "return 0")),
    ("S502", f("p: Mut[Pair]", "xs = p.left", "p.left = []", "return len(xs)"),
     f("p: Mut[Pair]", "xs = p.left", "p.right = []", "return len(xs)")),
    ("S503", f("p: Mut[Pair]", "both(p.left, p.left)", "return 0"), f("p: Mut[Pair]", "both(p.left, p.right)", "return 0")),
    ("S504", f("p: Mut[Pair], xs: list[int]", "p.left = xs", "return 0"), f("p: Mut[Pair], xs: Own[list[int]]", "p.left = xs", "return 0")),
    ("S505", f("p: Pair", "p.left = []", "return 0"), f("p: Mut[Pair]", "p.left = []", "return 0")),
    ("S505", f("p: Pair", "p.add(1)", "return 0"), f("p: Mut[Pair]", "p.add(1)", "return 0")),
    ("S506", f("p: Mut[Pair]", "return p.left", result="list[int]"), f("p: Mut[Pair]", "return clone(p.left)", result="list[int]")),
    ("S502", f("d: Mut[dict[str, list[int]]]", "row = d.get('a', [])", "d['a'] = []", "return len(row)"),
     f("d: Mut[dict[str, list[int]]]", "n = len(d.get('a', []))", "d['a'] = []", "return n")),
    ("S506", f("d: dict[str, list[int]]", "return d.get('a', [])", result="list[int]"),
     f("d: dict[str, list[int]]", "return list(d.get('a', []))", result="list[int]")),
    ("S502", f("xs: Mut[list[int]]", "for x in xs:", "    xs.append(x)", "return 0"),
     f("xs: Mut[list[int]]", "for x in tuple(xs):", "    xs.append(x)", "return 0")),
    ("S502", f("d: Mut[dict[str, int]]", "for k in d:", "    d[k] = 0", "return 0"),
     f("d: Mut[dict[str, int]]", "for k in tuple(d):", "    d[k] = 0", "return 0")),
    ("S502", f(GRID, "row = grid[0]", "grid.clear()", "return len(row)"), f(GRID, "row = grid[0]", "n = len(row)", "grid.clear()", "return n")),
    ("S502", f(GRID, "row = grid[0]", "grid[0] = [1]", "return len(row)"), f(GRID, "row = grid[0]", "grid[0].append(1)", "return len(row)")),
    ("S502", f(f"{GRID}, i: int", "row = grid[0]", "grid[i] = [1]", "row.append(1)", "return 0"),
     f(f"{GRID}, i: int", "row = grid[0]", "grid[i].append(1)", "row.append(1)", "return 0")),
    ("S502", f(GRID, "row = grid[0]", "grid.insert(0, [])", "row.append(1)", "return 0"),
     f(GRID, "row = grid[0]", "row.append(1)", "grid.insert(0, [])", "return 0")),
    ("S502", f("d: Mut[dict[str, list[int]]]", "row = d['a']", "del d['a']", "row.append(1)", "return 0"),
     f("d: Mut[dict[str, list[int]]]", "row = d['a']", "row.append(1)", "del d['a']", "return 0")),
    ("S502", f("d: Mut[dict[str, list[int]]]", "row = d.setdefault('a', [])", "d['b'] = []", "row.append(1)", "return 0"),
     f("d: Mut[dict[str, list[int]]]", "d['b'] = []", "row = d.setdefault('a', [])", "row.append(1)", "return 0")),
    ("S502", f(GRID, "for row in grid:", "    row.append(1)", "    grid[0].append(2)", "return 0"),
     f(f"{GRID}, other: Mut[list[list[int]]]", "for row in grid:", "    row.append(1)", "    other[0].append(2)", "return 0")),
    ("S502", f(GRID, "for row in grid:", "    row.append(1)", "    grid.append([])", "return 0"),
     f(GRID, "for row in grid:", "    row.append(1)", "grid.append([])", "return 0")),
    ("S502", f("", "rows = [[1], [2]]", "row = rows[0]", "rows = [[3]]", "return len(row)"),
     f("", "rows = [[1], [2]]", "row = rows[0]", "n = len(row)", "rows = [[3]]", "return n + len(rows)")),
    ("S502", f(GRID, "for row in grid:", "    for x in row:", "        grid[0].append(x)", "return 0"),
     f(f"{GRID}, out: Mut[list[int]]", "for row in grid:", "    for x in row:", "        out.append(x)", "return 0")),
    ("S502", f("xs: Mut[list[int]]", "for x in xs:", "    return push(xs, x)", "return 0"),
     f("xs: Mut[list[int]]", "for x in xs:", "    return x", "return push(xs, 0)")),
    ("S503", f("xs: Mut[list[int]]", "both(xs, xs)", "return 0"), f("xs: Mut[list[int]], ys: Mut[list[int]]", "both(xs, ys)", "return 0")),
    ("S503", f("", "t = ([1], [2])", "both(t[1], t[-1])", "return 0"), f("", "t = ([1], [2])", "both(t[1], t[-2])", "return 0")),
    ("S503", f(f"{GRID}, i: int", "row = grid[i]", "return mix(grid[0], row)"),
     f(f"{GRID}, i: int", "return mix(grid[0], grid[i])")),
    ("S503", f(GRID, "row = grid[0]", "return use(grid[len(grid) - 1], row.count)"),
     f(GRID, "return use(grid[len(grid) - 1], grid[0].count)")),
    ("S503", "async " + f(GRID, "await gather(add(grid[0], 1), gather_all(size(grid) for grid in grid))", "return 0"),
     "async " + f(GRID, "await gather(add(grid[0], 1), gather_all(size(grid) for grid in ([1], [2])))", "return 0")),
    ("S503", f(GRID, "both(grid[0], grid[0])", "return 0"), f(GRID, "both(grid[0], grid[1])", "return 0")),
    ("S503", f("xs: Mut[list[int]]", "xs.sort(key=lambda x: xs[0] - x)", "return 0"),
     f("xs: Mut[list[int]], ys: list[int]", "xs.sort(key=lambda x: ys[0] - x)", "return 0")),
    ("S503", f("xs: Mut[list[int]]", "xs.sort(key=xs.count)", "return 0"),
     f("xs: Mut[list[int]], ys: list[int]", "xs.sort(key=ys.count)", "return 0")),
    ("S503", f(OWN, "pair = (xs, xs)", "return len(pair)"), f(OWN, "pair = (xs, clone(xs))", "return len(pair)")),
    ("S504", f("xs: list[int]", "return xs", result="list[int]"), f("xs: list[int]", "return xs.copy()", result="list[int]")),
    ("S504", f("xs: Mut[list[int]]", "return drain(xs)"), f("xs: Mut[list[int]]", "return drain(xs.copy())")),
    ("S504", f(GRID, "out: list[list[int]] = []", "for row in grid:", "    out.append(row)", "return len(out)"),
     f(GRID, "out: list[list[int]] = []", "for row in grid:", "    out.append(clone(row))", "return len(out)")),
    ("S504", f("p: tuple[list[int], int]", "match p:", "    case (xs, _):", "        return xs", result="list[int]"),
     f("p: tuple[list[int], int]", "match p:", "    case (xs, n):", "        return n + len(xs)")),
    ("S504", f(OWN, "return app(lambda i: drain(xs) + i, 1)"), f(OWN, "return app(lambda i: len(xs) + i, 1) + drain(xs)")),
    ("S505", f("xs: list[int]", "xs.append(1)", "return 0"), f(OWN, "xs.append(1)", "return 0")),
    ("S505", f("grid: list[list[int]]", "row = grid[0]", "row.append(1)", "return 0"), f(GRID, "row = grid[0]", "row.append(1)", "return 0")),
    ("S505", f(f"{GRID}, c: bool", "row = grid[0]", "if c:", "    row = grid[1]", "row.append(1)", "return 0"),
     f(f"{GRID}, c: bool", "row = grid[1 if c else 0]", "row.append(1)", "return 0")),
    ("S505", f(GRID, "for row, n in zip(grid, (1, 2), strict=True):", "    row.append(n)", "return 0"),
     f(GRID, "for n, row in enumerate(grid):", "    row.append(n)", "return 0")),
    ("S505", f("d: dict[str, int]", "d['a'] = 1", "return 0"), f("d: Mut[dict[str, int]]", "d['a'] = 1", "return 0")),
    ("S505", f("xs: list[int]", "xs += [1]", "return len(xs)"), f("xs: list[int]", "ys = xs + [1]", "return len(ys)")),
    ("S506", f(GRID, "grid[1] = grid[0]", "return 0"), f(GRID, "grid[1] = clone(grid[0])", "return 0")),
    ("S506", f("grid: Own[list[list[int]]]", "return grid[0]", result="list[int]"),
     f("grid: Own[list[list[int]]]", "return grid.pop(0)", result="list[int]")),
    ("S506", f(GRID, "grid[0], grid[len(grid[0])] = grid[len(grid[0])], grid[0]", "return 0"),
     f(f"{GRID}, i: int", "grid[i], grid[i + 1] = grid[i + 1], grid[i]", "return 0")),
    ("S507", f("xs: list[int] | None", "if xs is None:", "    xs = []", "xs.append(1)", "return len(xs)"),
     f("xs: list[int] | None", "if xs is None:", "    xs = []", "return len(xs)")),
    ("S507", f(f"{GRID}, c: bool", "row = [1] if c else grid[0]", "return drain(row)"),
     f(f"{GRID}, c: bool", "row = [1] if c else grid[0]", "return len(row)")),
    ("S508", f("d: dict[str, list[int]]", "n = 0", "for kv in d.items():", "    n += len(kv[1])", "return n"),
     f("d: dict[str, list[int]]", "n = 0", "for _, v in d.items():", "    n += len(v)", "return n")),
    ("S509", SHELF, SHELF.replace("    def add", "    @mutating\n    def add").replace("    def _put", "    @mutating\n    def _put")),
]


@pytest.mark.parametrize(("code", "bad", "good"), PAIRS, ids=[f"{c}-{i}" for i, (c, _, _) in enumerate(PAIRS)])
def test_rule(code: str, bad: str, good: str) -> None:
    assert {d.code for d in check(module(bad))} == {code}
    assert [d.render() for d in check(module(good))] == []


def test_every_rule_is_tested() -> None:
    assert {c for c, r in RULES.items() if r.stage == "borrow"} == {code for code, _, _ in PAIRS}


ACCEPT: list[tuple[str, str]] = [
    ("a receiver whose arguments read it", f("xs: Mut[list[int]]", "xs.insert(len(xs), xs[0])", "xs[xs[0]] = xs[1]", "return 0")),
    ("return after the loop variable", f(OWN, "for x in xs:", "    if x > 0:", "        return xs", "return [0]", result="list[int]")),
    ("exchange of two names", f("", "a = [1]", "b = [2]", "a, b = b, a", "return a[0] * 10 + b[0]")),
    ("a view that moves on", f(GRID, "row = grid[0]", "for i in range(3):", "    row = grid[i]", "return len(row)")),
    ("views in nested loops", f("d: Mapping[str, list[list[int]]]", "n = 0", "for k, rows in d.items():", "    for i, row in enumerate(rows):",
                                "        n += i + sum(row) + len(k)", "return n")),
    ("a loop that rebuilds its accumulator", f("n: int", "xs = [0]", "for i in range(n):", "    ys = [x + i for x in xs]", "    xs = ys", "return xs",
                                               result="list[int]")),
    ("parts of a new tuple", f(OWN, "a, b = (xs, [1])", "a.append(1)", "b.append(2)", "return drain(a) + drain(b)")),
    ("moves on separate paths", f(f"{OWN}, c: bool", "if c:", "    return drain(xs)", "return drain(xs) + 1")),
    ("a move before each way out of a loop", f(OWN, "while True:", "    if len(xs) > 3:", "        break", "    xs.append(0)", "return drain(xs)")),
    ("a handler that keeps the argument", f("d: Mut[dict[str, int]], k: str", "try:", "    n = d[k]", "except KeyError:", "    d[k] = 0", "    n = 0",
                                            "finally:", "    d.clear()", "return n")),
    ("an immutable value rebound in its loop", f("s: str", "for c in s:", "    s = s.replace(c, '')", "return s", result="str")),
    ("a parameter bound again by a comprehension", f("xs: list[int]", "return sum([x for x in [xs[0] for xs in [[1], [2]]]]) + len(xs)")),
]


@pytest.mark.parametrize("body", [b for _, b in ACCEPT], ids=[label for label, _ in ACCEPT])
def test_accept(body: str) -> None:
    assert [d.render() for d in check(module(body))] == []


def test_possibly_equal_indices_are_an_obligation() -> None:
    (found,) = obligations(f(f"{GRID}, i: int, j: int", "both(grid[i], grid[j])", "return 0"))
    assert overlap(found.first, found.second) == "maybe"
    assert len(obligations(f(f"{GRID}, i: int, j: int", "grid[i].extend(grid[j])", "return 0"))) == 1
    assert obligations(f(GRID, "both(grid[0], grid[1])", "return 0")) == []


@pytest.mark.parametrize(("first", "second", "expected"), [
    ((), (ir.At(None),), "yes"),
    ((ir.Item(0),), (ir.Item(1),), "no"),
    ((ir.At(ir.Const(0)),), (ir.At(ir.Const(-1)),), "maybe"),
    ((ir.At(ir.Const(0)),), (ir.At(ir.Const(1)),), "no"),
    ((ir.At(ir.Const("a")),), (ir.At(ir.Const("b")),), "no"),
    ((ir.At(None),), (ir.At(None),), "maybe"),
    ((ir.At(None), ir.Item(0)), (ir.At(None), ir.Item(1)), "no"),
])
def test_overlap(first: tuple[ir.Projection, ...], second: tuple[ir.Projection, ...], expected: str) -> None:
    assert overlap(ir.Place("x", first), ir.Place("x", second)) == expected
    assert overlap(ir.Place("x", second), ir.Place("x", first)) == expected
    assert overlap(ir.Place("x", first), ir.Place("y", second)) == "no"


# --- walks along links --------------------------------------------------------------------------------------------------

LINKS = """\
@dataclass(slots=True)
class Tree:
    value: int
    left: Tree | None
    right: Tree | None
    kids: list[Tree]


"""


@pytest.mark.parametrize("body", [
    "    while node.left is not None:\n        node = node.left\n",
    "    while len(node.kids) > 0:\n        node = node.kids[0]\n",
    "    while node.left is not None and node.right is not None:\n        node = node.left if node.value > 0 else node.right\n",
    "    other = t\n    while node.left is not None and other.right is not None:\n        node, other = other.right, node.left\n",
    "    while True:\n        match node:\n            case Tree(left=Tree() as child):\n                node = child\n            case _:\n                break\n",
])
def test_a_loop_that_follows_links(body: str) -> None:
    """The analysis ends, and knows that `node` can be any part of the tree."""
    text = f"{PRELUDE}{LINKS}def f(t: Mut[Tree]) -> int:\n    node = t\n{body}"
    after = "    n = node.value\n    t.value = 1\n    return n\n"
    assert [d.code for d in check(SourceFile("t.py", text + after))] == []
    after = "    t.value = 1\n    return node.value\n"
    assert [d.code for d in check(SourceFile("t.py", text + after))] == ["S502"]


def test_a_method_that_changes_its_object_becomes_mutating() -> None:
    source = module(SHELF)
    assert [d.message for d in check(source)] == ["`_put` changes `self`, so it has to be `@mutating`", "`add` changes `self`, so it has to be `@mutating`"]
    fixed, applied = fix_text(source)
    assert len(applied) == 2 and check(SourceFile("t.py", fixed)) == []
    assert fixed == module(SHELF.replace("    def _put", "    @mutating\n    def _put").replace("    def add", "    @mutating\n    def add")).text


def test_a_property_cannot_change_its_object() -> None:
    text = SHELF.replace("    def size(self) -> int:\n        return len(self.books)", "    @property\n    def last(self) -> str:\n        return self.books.pop()")
    (found,) = [d for d in check(module(text)) if d.fix is None]
    assert found.code == "S509" and found.message.startswith("`last` only reads `self`")
