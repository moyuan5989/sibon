"""Random programs about ownership: nested mutable values, borrows, moves, swaps, captures and exceptions.

Programs are well typed by construction. Whether they obey the ownership rules is left to the checker.
"""
from __future__ import annotations

import random
import re
from collections.abc import Callable
from dataclasses import dataclass, field

INT, ROW, GRID, TABLE, PAIR, CELL, ENTRY, CRATE, FILLED, COUNTS = (
    "int", "list[int]", "list[list[int]]", "dict[int, list[int]]", "tuple[list[int], list[int]]", "tuple[list[int], int]",
    "tuple[int, list[int]]", "Crate", "defaultdict[int, list[int]]", "defaultdict[int, int]")
QUEUE = "deque[int]"
MUTABLE = (ROW, ROW, ROW, GRID, GRID, TABLE, PAIR, CELL, CRATE)

HEADER = """\
# sibon: 2027
from bisect import bisect_left, bisect_right, insort
from collections import defaultdict, deque
from collections.abc import Callable
from heapq import heapify, heappop, heappush
from sibon import Mut, Own, clone


def grow(xs: Mut[list[int]], n: int) -> int:
    xs.append(n)
    return len(xs)


def move_last(xs: Mut[list[int]], ys: Mut[list[int]]) -> None:
    if len(ys) > 0:
        y = ys.pop()
        xs.append(y)


def copy_into(xs: Mut[list[int]], ys: list[int]) -> None:
    for y in ys:
        xs.append(y)


def keep(xs: Own[list[int]]) -> list[list[int]]:
    return [xs]


def total(grid: list[list[int]]) -> int:
    return sum(len(row) for row in grid)


def add_row(grid: Mut[list[list[int]]], row: Own[list[int]]) -> None:
    grid.append(row)


def apply(f: Callable[[int], int], n: int) -> int:
    return f(n) + f(n + 1)


class Crate:
    def __init__(self, row: Own[list[int]], other: list[int], n: int = 0) -> None:
        if n > 2:
            row.append(n)
        self.row = row
        self.other = clone(other)
        self.row.extend(self.other)
        self.n = len(self.row)


def fill(c: Mut[Crate], n: int) -> int:
    c.row.append(n)
    c.n += 1
    return c.n
"""


@dataclass(frozen=True, slots=True)
class Signature:
    name: str
    params: tuple[tuple[str, str], ...]         # mode and type
    result: str


HELPERS = (
    Signature("grow", (("mut", ROW), ("ro", INT)), INT),
    Signature("move_last", (("mut", ROW), ("mut", ROW)), "None"),
    Signature("copy_into", (("mut", ROW), ("ro", ROW)), "None"),
    Signature("keep", (("own", ROW),), GRID),
    Signature("total", (("ro", GRID),), INT),
    Signature("add_row", (("mut", GRID), ("own", ROW)), "None"),
    Signature("fill", (("mut", CRATE), ("ro", INT)), INT),
)


@dataclass
class Generator:
    rng: random.Random
    functions: list[Signature] = field(default_factory=lambda: list(HELPERS))
    scope: list[tuple[str, str]] = field(default_factory=list[tuple[str, str]])
    fresh: int = 0
    fixed: set[str] = field(default_factory=set[str])       # names that cannot be assigned to
    readonly: set[str] = field(default_factory=set[str])    # names of borrowed values
    result: str = INT
    cleanup: int = 0
    before: list[str] = field(default_factory=list[str])    # statements that the current one needs

    def name(self) -> str:
        self.fresh += 1
        return f"v{self.fresh}"

    def names(self, ty: str) -> list[str]:
        return [n for n, t in self.scope if t == ty]

    # --- expressions --------------------------------------------------------------------------------

    def index(self) -> str:
        return self.rng.choice(("0", "0", "1", "-1", *self.names(INT)))

    def places(self, ty: str) -> list[str]:
        """Expressions that denote an existing value of type `ty`."""
        found = self.names(ty)
        if ty == ROW:
            found += [f"{g}[{self.index()}]" for g in self.names(GRID) + self.names(TABLE) + self.names(FILLED)]
            found += [f"{p}[{self.rng.choice(('0', '1', '-1'))}]" for p in self.names(PAIR)]
            found += [f"{c}.{self.rng.choice(('row', 'other'))}" for c in self.names(CRATE)]
            found += [f"{c}[0]" for c in self.names(CELL)] + [f"{e}[1]" for e in self.names(ENTRY)]
        return found

    def place(self, ty: str) -> str:
        found = self.places(ty)
        return self.rng.choice(found) if found else self.new(ty)

    def target(self, ty: str) -> str:
        """An existing value to change, usually one that this function may change."""
        found = self.places(ty)
        if self.rng.random() < 0.9:
            found = [p for p in found if re.split(r"[.\[]", p)[0] not in self.readonly]
        if found:
            return self.rng.choice(found)
        name = self.name()
        self.before.append(f"{name} = {self.new(ty)}")
        self.scope.append((name, ty))
        return name

    def number(self, depth: int = 0) -> str:
        rng = self.rng
        options: list[Callable[[], str]] = [
            lambda: str(rng.randrange(4)), lambda: rng.choice(self.names(INT) or ["2"]),
            lambda: f"len({self.place(rng.choice((ROW, GRID, TABLE)))})",
            lambda: f"{self.place(ROW)}[{self.index()}]",
            lambda: f"sum({self.place(ROW)})",
        ]
        if depth < 2:
            options += [
                lambda: f"{self.number(depth + 1)} + {self.number(depth + 1)}",
                lambda: f"total({self.place(GRID)})",
                lambda: f"{rng.choice(('bisect_left', 'bisect_right'))}({self.place(ROW)}, {self.number(depth + 1)})",
                lambda: f"apply({self.function(depth)}, {self.number(depth + 1)})",
                lambda: f"sum({self.number(depth + 1)} for _ in {self.place(ROW)})",
            ]
        return rng.choice(options)()

    def function(self, depth: int) -> str:
        x = self.name()
        self.scope.append((x, INT))
        body = self.number(depth + 1)
        self.scope.pop()
        return f"lambda {x}: {body}"

    def condition(self) -> str:
        operator = self.rng.choice(("<", ">", "==", "!=", ">="))
        return f"{self.number(1)} {operator} {self.number(1)}"

    def new(self, ty: str, depth: int = 0) -> str:
        """An expression that builds a value, though its parts may exist already."""
        rng = self.rng
        def part(t: str) -> str:
            return self.value(t, depth + 1)

        if ty == INT:
            return self.number()
        places = self.places(ty)
        options: list[Callable[[], str]] = []
        if places:
            options += [lambda: f"clone({rng.choice(places)})"] * 2
        if ty == ROW:
            options += [
                lambda: f"[{self.number(1)}, {self.number(2)}]", lambda: f"[{self.number(2)}]",
                lambda: f"[{self.number(1)} for _ in {self.place(ROW)}]", lambda: f"sorted({self.place(ROW)})",
                lambda: f"{self.place(ROW)} + {self.place(ROW)}", lambda: f"list({self.place(ROW)})",
                lambda: f"{self.place(ROW)}[1:]",
            ]
        elif ty == GRID:
            r = self.name()
            options += [
                lambda: f"[{part(ROW)}, {part(ROW)}]", lambda: f"[{part(ROW)}]", lambda: f"keep({part(ROW)})",
                lambda: f"[{rng.choice(('clone({})', '{}', '[len({})]')).format(r)} for {r} in {self.place(GRID)}]",
                lambda: f"[{part(ROW)} for _ in {self.place(ROW)}]",
            ]
        elif ty == TABLE:
            options += [lambda: f"{{0: {part(ROW)}, 1: {part(ROW)}}}",
                        lambda: f"{{{self.number(2)}: {part(ROW)}, 0: {part(ROW)}}}"]
        elif ty == PAIR:
            options += [lambda: f"({part(ROW)}, {part(ROW)})"]
        elif ty == CRATE:
            options += [lambda: f"Crate({part(ROW)}, {self.place(ROW)}{rng.choice(('', ', ' + self.number(1)))})"]
        else:
            options += [lambda: f"({part(ROW)}, {self.number(1)})"]
        return rng.choice(options)()

    def value(self, ty: str, depth: int = 0) -> str:
        """An existing value or a new one."""
        rng = self.rng
        places = self.places(ty)
        if places and rng.random() < 0.55:
            if rng.random() < 0.1:
                return f"({rng.choice(places)} if {self.condition()} else {self.value(ty, depth + 1)})"
            place = rng.choice(places)
            borrowed = "[" in place or "." in place or place in self.readonly
            return f"clone({place})" if borrowed and rng.random() < 0.8 else place
        return self.new(ty, depth)

    def call(self, fn: Signature) -> str:
        args = [self.target(t) if mode == "mut" else self.value(t) if mode == "own" or t == INT else self.place(t)
                for mode, t in fn.params]
        return f"{fn.name}({', '.join(args)})"

    def change(self) -> str:
        """A number with a call that changes something. The statement must not read anything but variables before it."""
        rng = self.rng
        call = rng.choice((
            lambda: f"{self.target(ROW)}.pop()", lambda: f"heappop({self.target(ROW)})", lambda: f"grow({self.target(ROW)}, {self.number(1)})",
            lambda: f"sum({self.target(GRID)}.pop())", lambda: f"{self.target(GRID)}.pop()[{self.index()}]",
            lambda: f"len({self.target(TABLE)}.pop({self.index()}, {self.value(ROW)}))"))()
        return rng.choice((
            lambda: f"{call} + {self.number(1)}", lambda: f"max({call}, {self.number(1)})", lambda: f"abs(-{call})",
            lambda: f"({self.number(1)} if {call} > {self.number(1)} else {self.number(1)})",
            lambda: f"int({call} > 1 and {self.condition()})", lambda: f"sum([{call}, {self.number(1)}])",
            lambda: f"{self.rng.choice(self.names(INT) or ['2'])} - {call}", lambda: f"max(1, {call}, {self.number(1)})",
            lambda: f"({rng.choice(self.names(ROW) or ['0'])}, {call})[1]"))()

    # --- statements ---------------------------------------------------------------------------------

    def bind(self, ty: str) -> str:
        """A name to assign to. A new name is in scope after the statement."""
        names = [n for n in self.names(ty) if n not in self.fixed]
        return self.rng.choice(names) if names and self.rng.random() < 0.35 else self.name()

    def assign(self, ty: str, value: str, target: str | None = None) -> list[str]:
        target = target or self.bind(ty)
        if (target, ty) not in self.scope:
            self.scope.append((target, ty))
        return [f"{target} = {value}"]

    def block(self, depth: int, names: list[tuple[str, str]] | None = None) -> list[str]:
        """An indented block. Its names are not visible after it."""
        size = len(self.scope)
        self.scope += names or []
        self.readonly |= {n for n, ty in names or [] if ty != ENTRY}
        lines = [line for _ in range(self.rng.choice((1, 1, 2))) for line in self.statement(depth + 1)]
        if self.rng.random() < 0.12 and self.cleanup == 0:
            lines.append(f"return {self.value(self.result)}")
        del self.scope[size:]
        return ["    " + line for line in lines]

    def loop(self, depth: int, header: str, names: list[tuple[str, str]]) -> list[str]:
        lines = [header]
        if self.rng.random() < 0.2:
            lines += [f"    if {self.condition()}:", f"        {self.rng.choice(('break', 'continue'))}"]
        return lines + self.block(depth, names)

    def compound(self, depth: int) -> list[str]:
        rng = self.rng
        a, b = self.name(), self.name()
        match rng.randrange(10):
            case 0 | 1:
                lines = [f"if {self.condition()}:", *self.block(depth)]
                return lines if rng.random() < 0.5 else [*lines, "else:", *self.block(depth)]
            case 2:
                return self.loop(depth, f"for {a} in {self.value(GRID)}:", [(a, ROW)])
            case 3:
                return self.loop(depth, f"for {a} in {self.value(ROW)}:", [(a, INT)])
            case 4:
                return self.loop(depth, f"for {a}, {b} in {self.place(TABLE)}.items():", [(a, INT), (b, ROW)])
            case 5:
                return self.loop(depth, f"for {a}, {b} in enumerate({self.place(GRID)}):", [(a, INT), (b, ROW)])
            case 6:
                return self.loop(depth, f"for {a} in range({rng.choice(('2', '3'))}):", [(a, INT)])
            case 7:
                body = self.block(depth)
                if rng.random() < 0.6:
                    return ["try:", *body, "except (IndexError, KeyError):", *self.block(depth)]
                self.cleanup += 1
                final = self.block(depth)
                self.cleanup -= 1
                return ["try:", *body, "finally:", *final]
            case 8:
                source = rng.choice((f"{self.place(TABLE)}.items()", f"enumerate({self.place(GRID)})",
                                     f"zip({self.place(ROW)}, {self.place(GRID)}, strict=True)"))
                lines = self.loop(depth, f"for {a} in {source}:", [(a, ENTRY)])
                return lines if rng.random() < 0.5 else [*lines, f"    {a}[1].append({self.number(1)})"]
            case _:
                return [f"match {self.value(PAIR)}:", f"    case ({a}, {b}):",
                        *("    " + line for line in self.block(depth, [(a, ROW), (b, ROW)]))]

    def simple(self) -> list[str]:
        rng = self.rng
        match rng.randrange(23):
            case 20:
                name = self.name()
                ty, made = rng.choice(((FILLED, "list"), (COUNTS, "int")))
                self.scope.append((name, ty))
                return [f"{name}: {ty} = defaultdict({made})"]
            case 21 | 22 if self.names(COUNTS) or self.names(FILLED):
                counts, filled = self.names(COUNTS), self.names(FILLED)
                options: list[Callable[[], list[str]]] = []
                if counts:
                    c = rng.choice(counts)
                    options += [lambda: [f"{c}[{self.number(1)}] += {self.number(1)}"], lambda: self.assign(INT, f"{c}[{self.number(1)}] + {self.number(1)}"),
                                lambda: self.assign(INT, f"{c}[{self.index()}] - {c}[{self.index()}]"), lambda: self.assign(INT, f"len({c})"),
                                lambda: self.assign(INT, f"{c}[{c}[{self.index()}]]"), lambda: self.assign(ROW, f"[{c}[k] for k in {c}]")]
                if filled:
                    f = rng.choice(filled)
                    options += [lambda: [f"{f}[{self.number(1)}].append({self.number(1)})"], lambda: self.assign(TABLE, f"dict({f})"),
                                lambda: self.assign(INT, f"len({f}[{self.index()}]) + len({f})"), lambda: [f"{f}[{self.index()}] = {self.value(ROW)}"]]
                return rng.choice(options)()
            case 0:
                lines = [] if self.names(QUEUE) else \
                    self.assign(QUEUE, f"deque({rng.choice((self.place(ROW), '[2, 1]', 'x for x in ' + self.place(ROW)))})")
                q = rng.choice(self.names(QUEUE))
                return lines + rng.choice((
                    lambda: [f"{q}.{rng.choice(('append', 'appendleft'))}({self.number(1)})"],
                    lambda: [f"{self.target(ROW)}.append({q}.{rng.choice(('popleft', 'pop'))}())"], lambda: self.assign(INT, f"{q}.popleft() + {self.number(1)}"),
                    lambda: self.assign(INT, f"{q}[{self.index()}] + len({q})"), lambda: self.assign(ROW, f"[x + 1 for x in {q}]"),
                    lambda: self.assign(ROW, f"list({q})"), lambda: self.assign(QUEUE, rng.choice((q, f"clone({q})", f"{q}.copy()"))),
                    lambda: [f"while {q}:", f"    {self.target(ROW)}.append({q}.popleft())"]))()
            case 1 | 2:
                ty = rng.choice(MUTABLE)
                return self.assign(ty, self.value(ty))
            case 3:
                return self.assign(INT, self.number())
            case 4:
                return [f"{self.target(GRID)}.append({self.value(ROW)})"]
            case 5 | 6:
                if rng.random() < 0.2:
                    row = rng.choice((self.target(ROW), f"{self.target(TABLE)}.setdefault({self.number(1)}, [])"))
                    return [f"{rng.choice(('insort', 'heappush'))}({row}, {self.number(1)})"]
                if rng.random() < 0.15:
                    return [f"heapify({self.target(ROW)})"]
                if rng.random() < 0.2:
                    row, a, b = self.target(ROW), rng.choice(("", "1", "-1", "n")), rng.choice(("", "2", "-1", "n"))
                    return [f"del {row}[{a}:{b}]" if rng.random() < 0.5 else f"{row}[{a}:{b}] = [{self.number(1)}, {self.number(1)}]"]
                method = rng.choice(("append({})", "insert(0, {})")).format(self.number(1))
                if rng.random() < 0.2:
                    row, x = self.target(ROW), self.number(1)
                    return [f"if {x} in {row}:", f"    {row}.remove({x})"]
                return [f"{self.target(ROW)}.{rng.choice((method, method, 'reverse()', 'clear()', 'sort()'))}"]
            case 7:
                row = self.target(ROW)
                if rng.random() < 0.5 and "[" not in row:
                    return [f"{row} += {self.place(ROW)}"]
                if rng.random() < 0.3:
                    return [f"{self.target(TABLE)}.setdefault({self.number(1)}, []).append({self.number(1)})"]
                return [f"{row}.extend({self.place(ROW)})"]
            case 8:
                if rng.random() < 0.3:
                    return [f"del {self.target(rng.choice(MUTABLE))}[{self.index()}]"]
                return [f"{self.target(rng.choice((GRID, TABLE)))}[{self.index()}] = {self.value(ROW)}"]
            case 9:
                return [f"{self.target(ROW)}[{self.index()}] {rng.choice(('=', '+='))} {self.number(1)}"]
            case 10:
                grid = self.target(GRID)
                i, j = self.index(), self.index()
                return [f"{grid}[{i}], {grid}[{j}] = {grid}[{j}], {grid}[{i}]"]
            case 11:
                a, b = self.name(), self.name()
                if rng.random() < 0.25:
                    lines = [f"{a}, {b} = {self.place(ROW)}"]
                    self.scope += [(a, INT), (b, INT)]
                    return lines
                source = self.value(PAIR) if rng.random() < 0.7 else f"{self.value(ROW)}, {self.value(ROW)}"
                self.scope += [(a, ROW), (b, ROW)]
                return [f"{a}, {b} = {source}"]
            case 12:
                return self.assign(ROW, f"{self.target(GRID)}.pop({rng.choice(('', '0'))})")
            case 13:
                return self.assign(ROW, f"{self.target(TABLE)}.pop({self.index()}, {self.value(ROW)})")
            case 14:
                ty = rng.choice(MUTABLE)
                return self.assign(ty, f"{self.place(ty)} if {self.condition()} else {self.new(ty)}")
            case 15:
                ty = rng.choice(MUTABLE)
                test, first, second = self.condition(), self.place(ty), self.new(ty)
                name = self.bind(ty)
                self.assign(ty, "", name)
                return [f"if {test}:", f"    {name} = {first}", "else:", f"    {name} = {second}"]
            case 16:
                change = self.change()
                names = [n for n in self.names(INT) if n not in self.fixed and n not in self.readonly]
                return rng.choice((
                    lambda: self.assign(INT, change), lambda: [f"{self.target(ROW)}[{self.index()}] = {change}"],
                    lambda: [f"{rng.choice(names)} += {change}"] if names else [f"_ = {change}"],
                    lambda: [f"if {change} > {self.number(1)}:", *self.block(2)],
                    lambda: [f"{self.target(ROW)}.append({change})"], lambda: [f"{rng.choice(('insort', 'heappush'))}({self.target(ROW)}, {change})"]))()
            case _:
                fn = rng.choice(self.functions)
                call = self.call(fn)
                if fn.result == "None" or rng.random() < 0.2:
                    return [call]
                return self.assign(fn.result, call)

    def statement(self, depth: int) -> list[str]:
        if depth < 3 and self.rng.random() < 0.3:
            return self.compound(depth)
        self.before = []
        lines = self.simple()
        return self.before + lines

    def definition(self, name: str) -> str:
        rng = self.rng
        params = [(rng.choice(("ro", "mut", "mut", "own")), rng.choice(MUTABLE)) for _ in range(rng.choice((1, 2, 2, 3)))]
        params += [("ro", INT)] * rng.randrange(2)
        self.result = rng.choice((INT, *MUTABLE))
        self.scope = [(f"p{i}", t) for i, (_, t) in enumerate(params)]
        self.fixed = {f"p{i}" for i, (mode, _) in enumerate(params) if mode == "mut"}
        self.readonly = {f"p{i}" for i, (mode, _) in enumerate(params) if mode == "ro"}
        wrap = {"ro": "{}", "mut": "Mut[{}]", "own": "Own[{}]"}
        shown = ", ".join(f"p{i}: {wrap[m].format(t)}" for i, (m, t) in enumerate(params))
        lines = [line for _ in range(rng.randrange(1, 6)) for line in self.statement(0)]
        lines.append(f"return {self.value(self.result)}")
        self.functions.append(Signature(name, tuple(params), self.result))
        return "\n".join([f"def {name}({shown}) -> {self.result}:", *("    " + line for line in lines)])


def program(rng: random.Random) -> str:
    generator = Generator(rng)
    return "\n\n\n".join([HEADER.rstrip("\n"), *(generator.definition(f"f{i}") for i in range(rng.choice((1, 2))))]) + "\n"
