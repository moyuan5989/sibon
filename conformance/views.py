"""Random programs that give names to parts of objects, and change the objects through the names and through full paths.

Whether a name can still be used is left to the checker.
"""
from __future__ import annotations

import random
from typing import Any

INT, ROW, GRID, BOX, BOXES, SHELF = "int", "list[int]", "list[list[int]]", "Box", "dict[int, Box]", "Shelf"

HEADER = """\
# sibon: 2027
from sibon import Mut


class Box:
    def __init__(self, n: int) -> None:
        self.n = n
        self.row = [n, n + 1]
        self.grid = [[n], [1, 2]]


class Shelf:
    def __init__(self) -> None:
        self.boxes = {0: Box(0), 1: Box(1), 2: Box(2)}
        self.spare = Box(7)
        self.grid = [[1], [2, 3], [4]]


def grow(row: Mut[list[int]], n: int) -> int:
    row.append(n)
    return len(row)


def both(a: Mut[list[int]], b: Mut[list[int]]) -> None:
    a.append(len(b))
    b.append(len(a))


def refill(box: Mut[Box], n: int) -> None:
    box.grid = [[n]]
    box.row.append(n)


def shrink(grid: Mut[list[list[int]]]) -> None:
    if len(grid) > 2:
        grid.pop(0)
"""

LOOKUPS = {
    ROW: ("_line", "def _line(shelf: Shelf, i: int) -> list[int]:\n    return shelf.grid[i]\n"),
    BOX: ("_box", "def _box(shelf: Shelf, i: int) -> Box:\n    return shelf.boxes[i]\n"),
    GRID: ("_grid", "def _grid(shelf: Shelf, i: int) -> list[list[int]]:\n    return _box(shelf, i).grid\n"),
}


class Generator:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.scope: dict[str, str] = {"shelf": SHELF, "i": INT, "k": INT}
        self.fresh = 0

    def index(self) -> str:
        return self.rng.choice(("0", "0", "1", "1", "-1", "2", "i", "k"))

    def path(self, ty: str, depth: int = 3) -> str:
        """An expression for an existing part, which starts at a name."""
        names = [n for n, t in self.scope.items() if t == ty]
        if names and (depth == 0 or self.rng.random() < 0.55):
            return self.rng.choice(names[-4:])
        if ty in LOOKUPS and self.rng.random() < 0.12:
            return f"{LOOKUPS[ty][0]}(shelf, {self.index()})"
        if depth == 0:
            return {SHELF: "shelf", BOX: "shelf.spare", BOXES: "shelf.boxes", GRID: "shelf.grid", ROW: "shelf.grid[0]"}[ty]
        match ty:
            case "list[int]":
                return f"{self.path(GRID, depth - 1)}[{self.index()}]" if self.rng.random() < 0.6 else f"{self.path(BOX, depth - 1)}.row"
            case "list[list[int]]":
                return f"{self.path(BOX, depth - 1)}.grid" if self.rng.random() < 0.6 else "shelf.grid"
            case "Box":
                return f"{self.path(BOXES, depth - 1)}[{self.index()}]" if self.rng.random() < 0.7 else "shelf.spare"
            case "dict[int, Box]":
                return "shelf.boxes"
            case _:
                return "shelf"

    def target(self, ty: str) -> str:
        """A path that an assignment can have on its left side."""
        while (found := self.path(ty)).endswith(")"):
            pass
        return found

    def name(self, ty: str) -> str:
        """A new name, or one that gets another value."""
        known = [n for n, t in self.scope.items() if t == ty and n not in ("shelf", "i", "k")]
        if known and self.rng.random() < 0.35:
            return self.rng.choice(known)
        self.fresh += 1
        return f"v{self.fresh}"

    def simple(self) -> list[str]:
        rng, n = self.rng, self.rng.randrange(5)
        match rng.randrange(22):
            case 0 | 1 | 2 | 3 | 4 | 5:
                ty = rng.choice((ROW, ROW, GRID, BOX, BOXES))
                path = self.path(ty)
                name = self.name(ty)
                self.scope[name] = ty
                return [f"{name} = {path}"]
            case 6 | 7 | 8:
                return [rng.choice((f"{self.path(ROW)}.append({n})", f"{self.path(ROW)}[{self.index()}] = {n}", f"{self.path(ROW)}[{self.index()}] += 1",
                                    f"{self.path(ROW)}.insert(0, {n})", f"{self.path(ROW)}.clear()", f"{self.target(ROW)} += [{n}]"))]
            case 9:
                return [f"{self.path(BOX)}.n += {n}"]
            case 10:
                return [rng.choice((f"{self.path(GRID)}.append([{n}])", f"{self.path(GRID)}.insert(0, [{n}])", f"{self.path(GRID)}.pop()",
                                    f"{self.path(GRID)}.reverse()", f"{self.path(GRID)}[{self.index()}] = [{n}]", f"shrink({self.path(GRID)})"))]
            case 11:
                return [rng.choice((f"{self.path(BOXES)}[{self.index()}] = Box({n})", f"del {self.path(BOXES)}[{self.index()}]", "shelf.spare = Box(3)",
                                    f"{self.path(BOX)}.grid = [[{n}], [{n}]]", f"{self.path(BOX)}.row = []", f"refill({self.path(BOX)}, {n})"))]
            case 12:
                return [rng.choice((f"grow({self.path(ROW)}, {n})", f"both({self.path(ROW)}, {self.path(ROW)})"))]
            case 13:
                grid = self.path(GRID)
                a, b = self.index(), self.index()
                return [f"{grid}[{a}], {grid}[{b}] = {grid}[{b}], {grid}[{a}]"]
            case 14:
                return [f"{rng.choice('ik')} = {n % 3}"]
            case 15:
                path, name = self.path(BOX), self.name(BOX)
                self.scope[name] = BOX
                return [f"{name} = {path}"]
            case 16:
                first, second = self.name(ROW), self.path(ROW)
                other = f"w{self.fresh}"
                found = f"{first}, {other} = {self.path(ROW)}, {second}"
                self.scope |= {first: ROW, other: ROW}
                return [found]
            case _:
                return [rng.choice((f"out.append(len({self.path(ROW)}))", f"out.extend({self.path(ROW)})", f"out.append({self.path(BOX)}.n)",
                                    f"out.append(sum(len(r) for r in {self.path(GRID)}))", f"out.append({self.path(ROW)}.pop())"))]

    def elements(self, depth: int) -> list[str]:
        """A loop over the parts of a collection, which may change them."""
        self.fresh += 1
        name, number = f"e{self.fresh}", f"n{self.fresh}"
        ty = self.rng.choice((ROW, BOX))
        whole = self.path(GRID if ty == ROW else BOXES)
        if ty == ROW:
            head = self.rng.choice((f"for {name} in {whole}:", f"for {number}, {name} in enumerate({whole}):"))
        else:
            head = self.rng.choice((f"for {name} in {whole}.values():", f"for {number}, {name} in {whole}.items():"))
        self.scope[name] = ty
        if number in head:
            self.scope[number] = INT
        change = f"{name}.append({self.rng.randrange(5)})" if ty == ROW else \
            self.rng.choice((f"{name}.n += 1", f"{name}.row.append(3)", f"{name}.grid[0] = [9]", f"refill({name}, 2)"))
        lines = [*self.block(self.rng.randint(0, 2), depth - 1), change, *self.block(self.rng.randint(0, 2), depth - 1)]
        if self.rng.random() < 0.25:
            lines += [f"if {self.rng.choice(('i == k', 'len(out) > 3'))}:", f"    {self.rng.choice(('break', 'continue'))}"]
        return [head, *(f"    {line}" for line in lines)]

    def block(self, size: int, depth: int) -> list[str]:
        found: list[str] = []
        for _ in range(size):
            kind = self.rng.random()
            if depth == 0 or kind < 0.8:
                found += self.simple()
                continue
            before = dict(self.scope)
            inner = [f"    {line}" for line in self.block(self.rng.randint(1, 4), depth - 1)]
            self.scope = dict(before)
            if kind < 0.87:
                found += [f"if {self.rng.choice(('i == k', 'i > 0', f'len({self.path(ROW)}) > 1'))}:", *inner]
                if self.rng.random() < 0.4:
                    found += ["else:", *(f"    {line}" for line in self.block(2, 0))]
                    self.scope = dict(before)
            elif kind < 0.92:
                found += self.elements(depth)
                self.scope = dict(before)
            elif kind < 0.96:
                self.fresh += 1
                found += [f"for j{self.fresh} in range({self.rng.randint(1, 3)}):", *inner]
                if self.rng.random() < 0.3:
                    found.append(f"    if {self.rng.choice(('i == k', 'len(out) > 6'))}:")
                    found.append(f"        {self.rng.choice(('break', 'continue'))}")
            else:
                found += ["try:", *inner, "except (IndexError, KeyError):", "    out.append(-1)"]
        return found


def _header(text: str) -> str:
    """The start of a program, with the private functions that the text needs."""
    used = {name for name, _ in LOOKUPS.values() if f"{name}(" in text}
    used |= {"_box"} if "_grid" in used else set()
    return "\n\n".join((HEADER, *(function for name, function in LOOKUPS.values() if name in used)))


def program(rng: random.Random) -> str:
    functions: list[str] = []
    for i in range(3):
        lines = Generator(rng).block(rng.randint(3, 9), 2)
        functions.append(f"def f{i}(i: int, k: int) -> tuple[list[int], Shelf]:\n    shelf = Shelf()\n    out: list[int] = []\n"
                         + "".join(f"    {line}\n" for line in lines) + "    return out, shelf\n")
    text = "\n\n".join(functions)
    return f"{_header(text)}\n\n{text}"


SEEN = ("out", "shelf.grid", "shelf.spare.row", "shelf.spare.grid", "shelf.boxes[0].grid", "shelf.boxes[1].row", "shelf.boxes[2].n")


def one(rng: random.Random) -> str:
    """A program with one function, which has no parameters."""
    lines = Generator(rng).block(rng.randint(3, 8), 1)
    start = (f"i = {rng.randrange(3)}", f"k = {rng.randrange(3)}", "shelf = Shelf()", "out: list[int] = []")
    body = "".join(f"    {line}\n" for line in (*start, *lines))
    return f"{_header(body)}\n\ndef claimed() -> None:\n{body}"


def claim(text: str, rng: random.Random) -> str | None:
    """A program of `one` that says at its end what a part of the objects is. Half of the time it is wrong."""
    space: dict[str, Any] = {"__name__": "program"}
    part = rng.choice(SEEN)
    try:
        exec(f"{text}    return locals()\n", space)
        value = eval(part, space["claimed"]())
    except (IndexError, KeyError):
        return None
    return f"{text}    assert {part} {rng.choice(('==', '!='))} {value!r}\n"
