"""Loops of a model that only look for a reason to refuse are conditions for a proof."""
import ast
import random
from typing import Any

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.surface.agree import derive

START = """\
from sibon import implements, invariant, mutating


class Model:
    def __init__(self) -> None:
        self.rows: list[tuple[int, int]] = []
        self.size = 2

    def near(self, a: int, n: int) -> None:
        if a == n + 1:
            raise RuntimeError(a)

    def check(self, n: int, m: int) -> int:
{body}
        return len(self.rows)


@implements(Model)
class Same:
    def __init__(self) -> None:
        self.rows: list[tuple[int, int]] = []
        self.size = 2

    def model(self) -> Model:
        model = Model()
        model.rows, model.size = self.rows.copy(), self.size
        return model

    def near(self, a: int, n: int) -> None:
        if a == n + 1:
            raise RuntimeError(a)

    def check(self, n: int, m: int) -> int:
        return len(self.rows)
"""


class Bodies:
    """Random loops that raise, go on with the next element, or look further in another loop."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.names = ["n", "m"]

    def test(self) -> str:
        one, other = self.rng.choice(self.names), self.rng.choice((*self.names, "self.size", "0", "1"))
        found = f"{one} {self.rng.choice(('==', '<', '!=', '>='))} {other}"
        return found if self.rng.random() < 0.7 else f"{found} and {self.rng.choice(self.names)} != 1"

    def block(self, depth: int) -> list[str]:
        found: list[str] = []
        for _ in range(self.rng.randint(1, 3)):
            kind = self.rng.random()
            if kind < 0.3:
                found += [f"if {self.test()}:", "    continue"]
            elif kind < 0.6:
                found += [f"if {self.test()}:", "    raise RuntimeError(n)"]
            elif kind < 0.7:
                found.append(f"self.near({self.rng.choice(self.names)}, n)")
            elif depth and kind < 0.85:
                found += [f"if {self.test()}:", *self.inside(self.block(depth - 1)), "else:", *self.inside(self.block(depth - 1))]
            elif depth:
                found += self.loop(depth - 1)
        return found or ["pass"]

    def inside(self, lines: list[str]) -> list[str]:
        return [f"    {line}" for line in lines]

    def loop(self, depth: int) -> list[str]:
        before = [*self.names]
        a, b = f"a{len(before)}", f"b{len(before)}"
        head, new = self.rng.choice(((f"for {a}, {b} in self.rows:", [a, b]), (f"for {a} in range(m):", [a]), (f"for {a}, {b} in self.rows[1:]:", [a, b])))
        self.names += new
        found = [head, *self.inside(self.block(depth))]
        self.names = before
        return found


def space_of(text: str) -> tuple[dict[str, Any], bool]:
    """The program with the functions of the model, and whether a loop is left in the one that says when `check` raises."""
    tree = ast.parse(text)
    assert derive(tree) == []
    refused = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "Model%check%refused")
    loops = any(isinstance(n, ast.For) for n in ast.walk(refused))
    for node in ast.walk(tree):                                     # no class needs its annotations or its contracts here
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            node.decorator_list = []
            node.body = [s for s in node.body if not (isinstance(s, ast.If) and isinstance(s.test, ast.Name) and s.test.id == "SPEC")]
    space: dict[str, Any] = {}
    exec(compile(ast.fix_missing_locations(tree), "model", "exec", dont_inherit=True), space)
    return space, loops


def test_the_condition_finds_what_the_loop_finds() -> None:
    rng = random.Random(5)
    raised = searched = 0
    for _ in range(400):
        text = START.format(body="\n".join(f"        {line}" for line in Bodies(rng).loop(2)))
        if "raise RuntimeError(n)" not in text.partition("return len")[0].partition("def check")[2]:
            continue
        space, loops = space_of(text)
        searched += not loops
        for _ in range(25):
            model = space["Model"]()
            model.rows = [(rng.randrange(4), rng.randrange(4)) for _ in range(rng.randrange(4))]
            n, m = rng.randrange(4), rng.randrange(4)
            try:
                model.check(n, m)
                outcome = ""
            except RuntimeError:
                outcome = "RuntimeError"
                raised += 1
            assert space["Model%check%refused"](model, n, m) == outcome, text
    assert raised > 1000 and searched > 100


SEATS = """\
# sibon: 2027
from __future__ import annotations

from sibon import clone, implements, mutating


class Seats:
    def __init__(self) -> None:
        self.taken: dict[int, tuple[int, int]] = {}

    def _check(self, key: int, low: int, high: int) -> None:
        for k, (a, b) in self.taken.items():
            if k == key:
                continue
            if low < b and a < high:
                raise RuntimeError(key)

    @mutating
    def take(self, key: int, low: int, high: int) -> None:
        if low >= high:
            raise ValueError(low)
        self._check(key, low, high)
        self.taken[key] = low, high


@implements(Seats)
class FastSeats:
    def __init__(self) -> None:
        self.taken: dict[int, tuple[int, int]] = {}

    def _seats(self) -> Seats:
        seats = Seats()
        seats.taken = clone(self.taken)
        return seats

    @mutating
    def take(self, key: int, low: int, high: int) -> None:
        if low >= high:
            raise ValueError(low)
        if not all(k == key or b <= low or high <= a for k, (a, b) in self.taken.items()):
            raise RuntimeError(key)
        self.taken[key] = low, high
"""


def test_a_model_can_refuse_in_a_loop() -> None:
    src = SourceFile("program.py", SEATS)
    assert check(src) == [] and {r.verdict for r in prove(src)} == {"proved"}
    wrong = SourceFile("program.py", SEATS.replace("or b <= low or high <= a for", "or b < low or high <= a for"))
    assert {r.function for r in prove(wrong) if r.verdict == "refuted"} == {"FastSeats.take"}
