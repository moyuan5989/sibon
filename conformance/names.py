"""Random programs about names and control flow.

A few names serve as constants, parameters, defaults, locals, record fields, loop variables, comprehension
targets, captures and handler names at once, and optional variables are narrowed across loops, `try` and
`finally`. Most programs are not well typed; the checker selects those that claim to be.
"""
from __future__ import annotations

import random
from collections.abc import Callable

NAMES = ("a", "b", "c", "N")
HEADER = """\
# sibon: 2027
from collections.abc import Callable
from dataclasses import dataclass
from sibon import Mut, Own


def apply(f: Callable[[int], int], n: int) -> int:
    return f(n) + f(n + 1)


def drain(xs: Own[list[int]]) -> int:
    n = len(xs)
    xs.clear()
    return n


def grow(xs: Mut[list[int]], n: int) -> int:
    xs.append(n)
    return len(xs)
"""


class Writer:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.types: dict[str, str] = {}
        self.functions: list[tuple[str, list[str], int]] = []       # name, types, how many have a default
        self.loops = 0
        self.cleanup = 0                # inside `finally`
        self.records = False
        self.borrowed: set[str] = set() # `Mut` parameters, which cannot be assigned to

    def name(self, ty: str) -> str:
        """Usually a name of the type; now and then another one, or `_`."""
        fitting = [n for n, t in self.types.items() if t == ty]
        roll = self.rng.random()
        return "_" if roll < 0.01 else self.rng.choice(fitting if fitting and roll < 0.95 else NAMES)

    def assigned(self, ty: str) -> str:
        """The target of an assignment, seldom one that the rules forbid."""
        name = self.name(ty)
        return "x" if name == "_" or (name in self.borrowed and self.rng.random() < 0.95) else name

    def binder(self) -> str:
        """A name for a comprehension or a lambda, which are scopes of their own."""
        return self.rng.choice((*NAMES, "x", "y", "_"))

    def block_name(self) -> str:
        """A name for `for`, `except` or `case`, which may not be used elsewhere in the function."""
        return self.rng.choice(NAMES) if self.rng.random() < 0.03 else f"v{self.rng.randrange(100)}"

    def simple_number(self) -> str:
        return self.number(1) if self.rng.random() < 0.05 else self.rng.choice(("0", "1", self.name("int")))

    # --- expressions --------------------------------------------------------------------------------

    def number(self, depth: int = 0) -> str:
        rng = self.rng
        options: list[Callable[[], str]] = [
            lambda: str(rng.randrange(4)), lambda: self.name("int"), lambda: self.name("int"),
            lambda: self.name("int | None"), lambda: "N",
        ]
        if depth < 2:
            options += [
                lambda: f"{self.number(depth + 1)} {rng.choice('+-*')} {self.number(depth + 1)}",
                lambda: f"{self.number(depth + 1)} // {self.number(depth + 1)}",
                lambda: f"({self.number(depth + 1)} if {self.condition(depth + 1)} else {self.number(depth + 1)})",
                lambda: f"sum([{self.clauses(depth)}])",
                lambda: f"sum(({self.clauses(depth)}), start={self.simple_number()})",
                lambda: f"max(({self.clauses(depth)}), default={self.simple_number()})",
                lambda: self.closure(depth),
                lambda: f"{rng.choice(('drain', 'len'))}({self.name('list[int]')})",
                lambda: self.call(depth),
            ]
            if self.records:
                options.append(lambda: f"R({rng.choice(('', self.number(depth + 1)))}).{rng.choice(NAMES)}")
        return rng.choice(options)()

    def closure(self, depth: int) -> str:
        x = self.binder()
        return f"apply(lambda {x}: {self.within([x], depth)}, {self.number(depth + 1)})"

    def within(self, names: list[str], depth: int) -> str:
        """A number in a scope that also has `names`."""
        saved, self.types = self.types, {**self.types, **{n: "int" for n in names if n != "_"}}
        text = self.number(depth + 1)
        self.types = saved
        return text

    def clauses(self, depth: int) -> str:
        rng = self.rng
        names = [self.binder() for _ in range(rng.choice((1, 1, 2, 3)))]
        text = ""
        for n in names:
            text += f" for {n} in {self.iterable(depth)}"
            if rng.random() < 0.3:
                text += f" if {self.within(names, depth)} > {self.within(names, depth)}"
        return self.within(names, depth) + text

    def iterable(self, depth: int) -> str:
        return self.rng.choice((f"range({self.number(depth + 1)})", self.name("list[int]"), "range(3)"))

    def call(self, depth: int) -> str:
        if not self.functions:
            return self.number(depth + 1)
        name, types, defaults = self.rng.choice(self.functions)
        given = types[:len(types) - self.rng.randrange(defaults + 1)]
        return f"{name}({', '.join(self.name(t) if t != 'int' else self.number(depth + 1) for t in given)})"

    def condition(self, depth: int = 0) -> str:
        optional = self.name("int | None")
        return self.rng.choice((f"{optional} is None", f"{optional} is not None", f"isinstance({optional}, int)",
                                f"{self.number(depth + 1)} > {self.number(depth + 1)}"))

    def leave(self) -> str:
        return f"if {self.condition()}: break"

    # --- statements ---------------------------------------------------------------------------------

    def block(self, depth: int) -> list[str]:
        lines: list[str] = []
        for _ in range(self.rng.choice((1, 1, 2, 3))):
            lines += self.statement(depth + 1)
            if lines[-1].startswith(("return", "raise", "break", "continue")):
                break
        return [f"    {line}" for line in lines]

    def bound(self, names: list[str], depth: int) -> list[str]:
        saved, self.types = self.types, {**self.types, **{n: "int" for n in names if n != "_"}}
        lines = self.block(depth)
        self.types = saved
        return lines

    def statement(self, depth: int = 0) -> list[str]:
        rng = self.rng
        if depth < 4 and rng.random() < 0.45:
            return self.compound(depth)
        simple: list[Callable[[], str]] = [
            lambda: f"{self.assigned('int')} = {self.number()}", lambda: f"{self.assigned('int')} += {self.number()}",
            lambda: f"{self.assigned('int | None')} = {self.number()}", lambda: f"{self.assigned('int | None')} = None",
            lambda: f"{self.assigned('int | None')} += {self.number()}", lambda: f"_ = {self.number()}",
            lambda: f"{self.name('list[int]')}.append({self.number()})",
            lambda: f"grow({self.name('list[int]')}, {self.number()})",
            lambda: f"{self.assigned('list[int]')} = [{self.number()}]",
        ]
        if not self.cleanup:
            simple += [lambda: f"return {self.number()}", lambda: "raise ValueError"]
        if self.loops:
            simple += [lambda: "break", lambda: "break", lambda: "continue"]
        return [rng.choice(simple)()]

    def compound(self, depth: int) -> list[str]:
        rng = self.rng
        kind = rng.randrange(6)
        if kind == 0:
            other = ["else:", *self.block(depth)] if rng.random() < 0.5 else []
            return [f"if {self.condition()}:", *self.block(depth), *other]
        if kind in (1, 2):
            self.loops += 1
            x = self.block_name()
            lines = [f"for {x} in {self.iterable(0)}:", *self.bound([x], depth)] if kind == 1 \
                else [f"while {rng.choice(('True', self.condition()))}:", *self.block(depth), f"    {self.leave()}"]
            self.loops -= 1
            return lines
        if kind == 3:
            x = self.block_name()
            pattern = rng.choice((f"int({x})", f"int() as {x}", "0"))
            return [f"match {self.name('int | None')}:", f"    case {pattern}:",
                    *(f"    {line}" for line in self.bound([x], depth)),
                    f"    case {rng.choice(('_', 'None'))}:", *(f"    {line}" for line in self.block(depth))]
        lines = ["try:", *self.block(depth)]
        if kind == 4:
            binding = rng.choice(("", f" as {self.block_name()}"))
            lines += [f"except {rng.choice(('ValueError', 'ZeroDivisionError'))}{binding}:", *self.block(depth)]
        if kind == 5 or rng.random() < 0.4:
            loops, self.loops = self.loops, 0
            self.cleanup += 1
            lines += ["finally:", *self.block(depth)]
            self.cleanup -= 1
            self.loops = loops
        return lines

    # --- definitions --------------------------------------------------------------------------------

    def default(self) -> str:
        return self.rng.choice(("1", "N", "N", *NAMES))

    def definition(self, name: str) -> str:
        rng = self.rng
        names = rng.sample(NAMES, rng.choice((1, 2, 3)))
        types = [rng.choice(("int", "int | None", "Mut[list[int]]", "Own[list[int]]")) for _ in names]
        types.sort(key=lambda t: "list" not in t)
        defaults = rng.randrange(sum("list" not in t for t in types) + 1)
        params = [f"{n}: {t}" + (f" = {self.default()}" if i >= len(names) - defaults else "")
                  for i, (n, t) in enumerate(zip(names, types, strict=True))]
        self.types = {n: "list[int]" if "list" in t else t for n, t in zip(names, types, strict=True)}
        self.borrowed = {n for n, t in zip(names, types, strict=True) if t.startswith("Mut")}
        body: list[str] = []
        for local in rng.sample(NAMES, 2):
            if local not in self.types:
                self.types[local] = rng.choice(("int", "int | None", "list[int]"))
                value = "[1]" if self.types[local] == "list[int]" else rng.choice(("1", "2") if self.types[local] == "int" else ("1", "None"))
                body.append(f"{local}: {self.types[local]} = {value}")
        body += [line for _ in range(rng.randrange(1, 4)) for line in self.statement()]
        self.functions.append((name, [self.types[n] for n in names], defaults))
        return "\n".join([f"def {name}({', '.join(params)}) -> int:", *(f"    {line}" for line in [*body, f"return {self.number()}"])])

    def record(self) -> str:
        first, second = self.rng.sample(NAMES, 2)
        self.records = True
        return f"@dataclass(frozen=True, slots=True)\nclass R:\n    {first}: int = {self.default()}\n    {second}: int = {self.default()}"


def program(rng: random.Random) -> str:
    writer = Writer(rng)
    constants = [f"{n} = {rng.randrange(1, 5)}" for n in ("N", *rng.sample(NAMES[:3], rng.randrange(2)))]
    parts = [HEADER.rstrip("\n"), "\n".join(constants)]
    if rng.random() < 0.2:
        parts.append(writer.record())
    parts += [writer.definition(f"f{i}") for i in range(rng.choice((1, 2)))]
    if rng.random() < 0.1:
        parts.append(parts.pop(1))
    return "\n\n\n".join(parts) + "\n"
