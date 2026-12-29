"""Generic data classes. The correct programs are in `conformance/proofs/generic_classes.py`."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Annotated, NewType, Protocol

from annotated_types import Ge

from sibon import SPEC, Capability, Mut, decreases, ensures, ghost, invariant, lemma, mutating, old, requires

UserId = NewType("UserId", int)


@dataclass(slots=True)
class Stack[T]:
    items: list[T] = field(default_factory=list[T])


@dataclass(frozen=True, slots=True)
class Pair[A, B]:
    first: A
    second: B


"""


def source(text: str) -> SourceFile:
    return SourceFile("program.py", HEADER + text)


def verdicts(text: str) -> dict[str, str]:
    src = source(text)
    assert check(src) == []
    return {r.function: r.verdict for r in prove(src) if r.function != "<module>"}


@pytest.mark.parametrize("code, text", [
    ("S404", "def f(s: Stack) -> int:\n    return 0"),
    ("S404", "def f(s: Stack[int, int]) -> int:\n    return 0"),
    ("S404", "@dataclass(frozen=True, slots=True)\nclass Loop[T]:\n    inner: Loop[T]"),
    ("S404", "@dataclass(frozen=True, slots=True)\nclass A:\n    p: Pair[A, int]"),
    ("S405", "def f(s: Stack[int | None]) -> int:\n    return 0"),
    ("S405", "def f(p: Pair[int, int] | Pair[str, int]) -> int:\n    return 0"),
    ("S407", "def f(s: Stack[list[int]]) -> int:\n    return 0"),
    ("S407", "def f(s: Stack[Stack[int]]) -> int:\n    return 0"),
    ("C408", "def f() -> int:\n    s = Stack()\n    return len(s.items)"),
    ("S403", "@dataclass(frozen=True, slots=True)\nclass Tag[T]:\n    v: T\n    T: int"),
    ("S410", "def f[T](x: T, n: int) -> int:\n    if SPEC:\n        decreases(x, n)\n    return 0"),
    ("S410", "def f(p: Pair[int, str]) -> Pair[str, int]:\n    return p"),
    ("S410", "def f() -> Pair[int, str]:\n    return Pair('a', 1)"),
    ("S410", "def f() -> Pair[int, str]:\n    return Pair[str, int]('a', 1)"),
    ("S410", "def f(u: UserId) -> Pair[UserId, int]:\n    return Pair(1, u)"),
    ("S410", "def f(s: Stack[int] | None) -> bool:\n    return isinstance(s, Stack[int])"),
    ("S410", "@dataclass(frozen=True, slots=True)\nclass Grow[T]:\n    x: T\n    more: Grow[Pair[T, T]] | None = None\n\n\n"
             "def f(g: Grow[int]) -> int:\n    return 0"),
    ("S410", "@dataclass(frozen=True, slots=True)\nclass R[T]:\n    x: T\n\n    def f(self) -> int:\n        return R(Pair(self.x, 1)).f()\n\n\n"
             "def g() -> int:\n    return R(1).f()"),
    ("S411", "def f(p: Pair[int, str], q: Pair[str, int]) -> bool:\n    return p == q"),
    ("S412", "@dataclass(frozen=True, slots=True)\nclass Two[T]:\n    x: T\n    y: T\n\n    def less(self) -> bool:\n"
             "        return self.x < self.y"),
    ("U001", "def f(s: Stack[Annotated[int, Ge(0)]]) -> int:\n    return 0"),
    ("U001", "class Wrong[T](Exception):\n    pass"),
    ("U001", "@dataclass(frozen=True, slots=True)\nclass One:\n    def f[T](self, x: T) -> T:\n        return x"),
])
def test_reject(code: str, text: str) -> None:
    assert code in {d.code for d in check(source(text + "\n"))}


def test_new_types_as_arguments() -> None:
    assert verdicts("""\
def f(u: UserId, s: Mut[Stack[UserId]]) -> Pair[UserId, Pair[int, int]]:
    if SPEC:
        ensures(lambda r: r.first == u and s.items == old(s.items) + [u])
    s.items.append(u)
    return Pair(u, Pair(1, 2))
""") == {"f": "proved"}


def test_a_method_cannot_show_its_object_while_the_invariant_is_false() -> None:
    assert verdicts("""\
@dataclass(slots=True)
class Counted[T]:
    items: list[T]
    n: int

    @invariant
    def right(self) -> bool:
        return self.n == len(self.items)

    def gap(self) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        return self.n - len(self.items)

    @mutating
    def add(self, x: T) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        self.items.append(x)
        gap = self.gap()
        self.n += 1
        return gap
""") == {"Counted.right": "proved", "Counted.gap": "proved", "Counted.add": "refuted"}


def test_false_contracts() -> None:
    assert verdicts("""\
@dataclass(frozen=True, slots=True)
class Box[T]:
    x: T
    y: T

    def same(self) -> bool:
        if SPEC:
            ensures(lambda r: r)
        return self.x == self.y

    def turned(self) -> Box[T]:
        if SPEC:
            ensures(lambda r: r == self)
        return Box(self.y, self.x)


def f(b: Box[bool]) -> bool:
    if SPEC:
        ensures(lambda r: not r)
    return b.same()
""") == {"Box.same": "refuted", "Box.turned": "refuted", "f": "refuted"}


def test_the_invariant_of_an_instance_is_an_obligation() -> None:
    found = verdicts("""\
@dataclass(slots=True)
class Counted[T]:
    items: list[T] = field(default_factory=list[T])
    n: int = 0

    @invariant
    def right(self) -> bool:
        return self.n == len(self.items)

    @mutating
    def add(self, x: T) -> None:
        self.items.append(x)


def made() -> int:
    return len(Counted([1]).items)


def changed(c: Mut[Counted[str]]) -> None:
    c.n += 1
""")
    assert found == {"Counted.right": "proved", "Counted.add": "refuted", "made": "refuted", "changed": "refuted"}


def test_a_recursion_through_an_instance_needs_a_measure() -> None:
    """Otherwise the proof of the generic method would rest on itself."""
    found = verdicts("""\
@dataclass(frozen=True, slots=True)
class R[T]:
    x: T

    def one(self) -> int:
        if SPEC:
            ensures(lambda n: n == 1)
        return other(self.x)


def other[T](x: T) -> int:
    if SPEC:
        ensures(lambda n: n == 1)
    return R(x).one()


def number() -> int:
    if SPEC:
        ensures(lambda n: n == 1)
    return R(3).one()
""")
    assert found["R.one"] != "proved" and found["other"] != "proved"


def test_an_invariant_that_calls_its_own_class() -> None:
    found = verdicts("""\
@ghost
def fine[T](r: Odd[T]) -> bool:
    if SPEC:
        ensures(lambda b: b)
    return r.n == 0


@dataclass(frozen=True, slots=True)
class Odd[T]:
    x: T
    n: int

    @invariant
    def good(self) -> bool:
        return fine(self)


def made() -> Odd[str]:
    return Odd("a", 1)
""")
    assert "proved" not in {found["fine"], found["made"]}


def test_an_exception_that_leaves_the_invariant_broken() -> None:
    src = source("""\
@dataclass(slots=True)
class Counted[T]:
    items: list[T]
    n: int

    @invariant
    def right(self) -> bool:
        return self.n == len(self.items)

    @mutating
    def pop(self) -> None:
        self.n -= 1
        if self.n == 0:
            raise ValueError()
        self.n += 1
""")
    report = next(r for r in prove(src) if r.function == "Counted.pop")
    assert [(o.goal.kind, o.goal.text.partition(" is ")[0]) for o in report.open] == [("class invariant", "Counted.right")]


# One proof stands for all types. So a call for another type has to be smaller in the measure of that proof, in which a
# value of type `T` has no size, even if it is a number or has parts in the call.
@pytest.mark.parametrize("name, code", [
    ("never", """
@lemma
def never[T](x: T, n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(1 == 2)
    never(-1, n + 1)
"""),
    ("never", """
@lemma
def never[T](x: T, n: int) -> None:
    if SPEC:
        requires(n >= 9)
        ensures(1 == 2)
    never("abc", n + 1)
"""),
    ("Box.loop", """
@dataclass(frozen=True, slots=True)
class Box[T]:
    v: T

    def loop(self, n: int) -> int:
        if SPEC:
            requires(n > 4)
            ensures(lambda r: r > 0 and r < 0)
        return Box("abc").loop(n + 1)
"""),
    ("start", """
@dataclass(frozen=True, slots=True)
class Box[T]:
    v: T


@lemma
def start(t: tuple[int, ...], n: int) -> None:
    if SPEC:
        requires(len(t) > 2 and n > 9)
        ensures(1 == 2)
    again(Box(t[2:]), n + 100)


@lemma
def again[T](b: Box[T], n: int) -> None:
    if SPEC:
        requires(n > 9)
        ensures(1 == 2)
    start((1, 2, 3), n - 1)
"""),
])
def test_recursion_for_another_type_needs_a_smaller_measure(name: str, code: str) -> None:
    assert verdicts(code)[name] != "proved"


def test_many_copies_of_a_class_are_an_error_and_not_a_hang() -> None:
    found = check(source("""
@dataclass(frozen=True, slots=True)
class Both[T]:
    v: T

    def left(self) -> Both[Pair[T, int]]:
        return Both(Pair(self.v, 1))

    def right(self) -> Both[Pair[int, T]]:
        return Both(Pair(1, self.v))


def f(b: Both[int]) -> int:
    return b.v
"""))
    assert any("must not grow" in d.message for d in found)
