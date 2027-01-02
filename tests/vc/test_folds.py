"""Loops as functions: in definitions, and compared with other loops."""
import random
from typing import Any

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

SHOP = '''\
# sibon: 2027
from __future__ import annotations

from sibon import clone, implements, mutating


class Shop:
    def __init__(self) -> None:
        self.stock: dict[str, int] = {}
        self.log: list[str] = []
        self.count = 0

    @mutating
    def add(self, names: list[str]) -> int:
        new = 0
        for name in names:
            if name not in self.stock:
                new += 1
                self.stock[name] = 0
            self.stock[name] += 1
            self.log.append(name)
            self.count += 1
        return new

    @mutating
    def drop(self, names: list[str]) -> None:
        for name in names:
            if name in self.stock:
                del self.stock[name]

    def dearest(self, prices: dict[str, int]) -> int:
        best = 0
        for name, n in self.stock.items():
            if name in prices and prices[name] * n > best:
                best = prices[name] * n
        return best

    def first(self, prices: dict[str, int], limit: int) -> str | None:
        for name, n in self.stock.items():
            if name not in prices:
                continue
            if prices[name] * n > limit:
                return name
        return None

    def listed(self, least: int) -> list[str]:
        found: list[str] = []
        for name, n in self.stock.items():
            if n >= least:
                found.append(name)
        return found


@implements(Shop)
class Other:
    def __init__(self) -> None:
        self.stock: dict[str, int] = {}
        self.names: list[str] = []

    def shop(self) -> Shop:
        shop = Shop()
        shop.stock = clone(self.stock)
        shop.log = clone(self.names)
        shop.count = len(self.names)
        return shop

    @mutating
    def add(self, names: list[str]) -> int:
        fresh = 0
        for x in names:
            if x not in self.stock:
                self.stock[x] = 0
                fresh += 1
            self.stock[x] += 1
        self.names.extend(names)
        return fresh

    @mutating
    def drop(self, names: list[str]) -> None:
        for name in names:
            self.stock.pop(name, 0)

    def dearest(self, prices: dict[str, int]) -> int:
        most = 0
        for x, k in self.stock.items():
            if x in prices:
                price = prices[x] * k
                if price > most:
                    most = price
        return most

    def first(self, prices: dict[str, int], limit: int) -> str | None:
        for x, k in self.stock.items():
            if x in prices and prices[x] * k > limit:
                return x
        return None

    def listed(self, least: int) -> list[str]:
        return [x for x, n in self.stock.items() if n >= least]
'''


def verdicts(text: str) -> dict[str, str]:
    src = SourceFile("program.py", text)
    assert check(src) == [], text
    return {r.function: r.verdict for r in prove(src)}


def test_loops_that_do_the_same_need_no_invariant() -> None:
    assert {*verdicts(SHOP).values()} == {"proved"}


def test_loops_that_do_something_else_are_refuted() -> None:
    model, other = SHOP.split("@implements(Shop)")
    for method, old, new in [
        ("add", "fresh += 1", "fresh += 2"), ("add", "self.stock[x] = 0", "self.stock[x] = 1"), ("add", "extend(names)", "extend(names[1:])"),
        ("drop", "self.stock.pop(name, 0)", "self.stock.pop(name, 0)\n            break"),
        ("dearest", "price > most", "price > 7"), ("dearest", "most = 0", "most = 1"), ("dearest", "prices[x] * k\n", "prices[x] + k\n"),
        ("first", "> limit", ">= limit"), ("first", "in self.stock.items():\n            if x in prices and", "in reversed(self.stock.items()):\n            if x in prices and"),
        ("listed", "n >= least", "n > least"),
    ]:
        assert other.count(old), old
        found = verdicts(f"{model}@implements(Shop){other.replace(old, new, 1)}")
        assert {n for n, v in found.items() if v != "proved"} == {f"Other.{method}"} and found[f"Other.{method}"] == "refuted", (old, new, found)


class Loops:
    """A random function with a loop, and another way to write it that means the same, or nearly."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng

    def value(self) -> str:
        return self.rng.choice(("x", "a", "b", "k", "1", "x + a", "b + 1", "len(out)", "x * k"))

    def test(self) -> str:
        return f"{self.rng.choice(('x', 'a', 'b', 'len(out)'))} {self.rng.choice(('<', '==', '>='))} {self.rng.choice(('k', '0', '2', 'a', 'x'))}"

    def simple(self) -> str:
        return self.rng.choice((f"a = {self.value()}", f"b += {self.value()}", f"a = b + {self.value()}", f"out.append({self.value()})", "a -= 1", f"b = {self.value()}"))

    def block(self, depth: int) -> list[str]:
        found: list[str] = []
        for _ in range(self.rng.randint(1, 3)):
            kind = self.rng.random()
            if kind < 0.5 or not depth:
                found.append(self.simple())
            elif kind < 0.75:
                found += [f"if {self.test()}:", *(f"    {s}" for s in self.block(depth - 1)), "else:", *(f"    {s}" for s in self.block(depth - 1))]
            else:
                found += [f"if {self.test()}:", f"    {self.rng.choice(('continue', 'break', 'return out'))}"]
        return found

    def changed(self, lines: list[str]) -> list[str]:
        """Two neighbours in the other order, a line less, or another operator."""
        lines = [*lines]
        for _ in range(self.rng.randint(0, 2)):
            at = self.rng.randrange(len(lines))
            plain = [i for i, s in enumerate(lines) if not s.lstrip().startswith(("if", "else", "continue", "break", "return"))]
            pairs = [i for i in plain if i + 1 in plain and len(lines[i]) - len(lines[i].lstrip()) == len(lines[i + 1]) - len(lines[i + 1].lstrip())]
            if pairs and self.rng.random() < 0.6:
                i = self.rng.choice(pairs)
                lines[i], lines[i + 1] = lines[i + 1], lines[i]
            elif " < " in lines[at]:
                lines[at] = lines[at].replace(" < ", " <= ")
            elif " == " in lines[at]:
                left, right = lines[at].strip().removeprefix("if ").removesuffix(":").split(" == ")
                lines[at] = lines[at].replace(f"{left} == {right}", f"{right} == {left}")
            elif lines[at].strip() == "b += 1":
                lines[at] = lines[at].replace("b += 1", "b = 1 + b")
        return lines


def function(name: str, lines: list[str], promise: str) -> str:
    body = "\n".join(f"        {line}" for line in lines)
    return f"def {name}(xs: list[int], k: int) -> list[int]:\n{promise}    a = 0\n    b = k\n    out: list[int] = []\n    for x in xs:\n{body}\n    out.append(a)\n    return out + [b]\n\n\n"


def compared(rng: random.Random, programs: int) -> tuple[int, int]:
    """How many pairs of loops that are written differently are proved to do the same, and how many do not."""
    proved = different = 0
    for _ in range(programs):
        loops = Loops(rng)
        lines = loops.block(2)
        other = loops.changed(lines)
        promise = "    if SPEC:\n        ensures(lambda r: r == one(xs, k))\n"
        text = f"# sibon: 2027\nfrom sibon import SPEC, ensures\n\n\n{function('one', lines, '')}{function('two', other, promise)}"
        src = SourceFile("program.py", text)
        if check(src):
            continue
        space: dict[str, Any] = {"SPEC": False}
        exec(compile(text.replace("from sibon import SPEC, ensures\n", ""), "program", "exec"), space)
        same = all(space["one"](xs, k) == space["two"](xs, k) for _ in range(400)
                   for xs, k in [([rng.randrange(-2, 4) for _ in range(rng.randrange(5))], rng.randrange(-1, 4))])
        verdict = next(r.verdict for r in prove(src) if r.function == "two")
        assert same or verdict != "proved", text
        proved += verdict == "proved" and lines != other
        different += not same
    return proved, different


def test_no_loops_are_the_same_that_give_other_results() -> None:
    proved, different = compared(random.Random(11), 60)
    assert proved >= 10 and different >= 5, (proved, different)


EARLY = '''\
# sibon: 2027
from sibon import SPEC, ensures


def one(xs: list[int], k: int) -> int:
    seen = 0
    for x in xs:
        seen += x
        if seen > k:
            {leave}
    return {result}


def two(xs: list[int], k: int) -> int:
    if SPEC:
        ensures(lambda r: r == one(xs, k))
    seen = 0
    for x in xs:
        if seen + x > k:
            {leave}
        seen += x
    return {result}
'''


def test_a_variable_can_differ_once_a_loop_is_left() -> None:
    assert verdicts(EARLY.format(leave="return x", result="seen"))["two"] == "proved"
    assert verdicts(EARLY.format(leave="break", result="k"))["two"] == "proved"
    assert verdicts(EARLY.format(leave="return seen", result="k"))["two"] == "refuted"
    assert verdicts(EARLY.format(leave="break", result="seen"))["two"] == "refuted"
