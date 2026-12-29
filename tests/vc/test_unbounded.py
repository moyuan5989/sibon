"""`forall` and `exists` over the values of a type: proofs, counterexamples, and what a run cannot tell."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove, run_contracts

PROGRAM = """\
# sibon: 2027
from __future__ import annotations
from sibon import SPEC, Mut, ensures, exists, forall, implies, lemma, old, requires


def false_for_seven(n: int) -> int:
    if SPEC:
        ensures(lambda r: forall(int, lambda k: implies(k > r, k > n + 1)))
    return n


def drops_others(d: Mut[dict[str, int]], key: str) -> None:
    if SPEC:
        ensures(forall(str, lambda k: implies(k != key, (k in d) == (k in old(d)))))
    d.clear()


@lemma
def no_witness() -> None:
    if SPEC:
        ensures(exists(int, lambda k: k > 5 and k < 6))


@lemma
def needs_witness(n: int) -> None:
    if SPEC:
        ensures(exists(int, lambda k: k > n))


@lemma
def given_witness(n: int) -> None:
    if SPEC:
        ensures(exists(int, lambda k: k > n))
    assert n + 1 > n


def undefined(xs: list[int]) -> int:
    if SPEC:
        ensures(forall(int, lambda i: xs[i] == xs[i]))
    return 0


@lemma
def contradiction(xs: list[int]) -> None:
    if SPEC:
        requires(forall(int, lambda x: x in xs))
        ensures(len(xs) > 0)


def caller() -> int:
    if SPEC:
        contradiction([1])
    return 1


def shadows(xs: list[int]) -> bool:
    if SPEC:
        requires(len(xs) == 2)
        ensures(lambda r: r == forall(int, lambda i: implies(0 <= i < 1, exists(int, lambda j: 0 <= j < 1 and xs[j] == xs[i + 1]))))
    return xs[0] == xs[1]
"""


def test_only_what_holds_is_proved() -> None:
    src = SourceFile("program.py", PROGRAM)
    assert not check(src)
    assert {r.function: r.verdict for r in prove(src) if r.function != "<module>"} == {
        "false_for_seven": "refuted", "drops_others": "refuted", "no_witness": "unproved", "needs_witness": "proved", "given_witness": "proved",
        "undefined": "refuted", "contradiction": "unproved", "caller": "refuted", "shadows": "proved",
    }


HEADER = "# sibon: 2027\nfrom typing import Annotated\nfrom annotated_types import Ge\nfrom sibon import SPEC, ensures, forall, invariant, requires\n\n\n"


@pytest.mark.parametrize(("text", "code"), [
    ("def f(x: int) -> int:\n    if SPEC:\n        requires(forall(Annotated[int, Ge(0)], lambda y: y >= x))\n    return x\n", "S424"),
    ("def f(x: int) -> int:\n    if SPEC:\n        requires(forall(int, x))\n    return x\n", "S424"),
    ("def f(x: int) -> int:\n    if SPEC:\n        requires(forall(5, lambda y: y >= x))\n    return x\n", "S404"),
    ("def f(x: int) -> bool:\n    return forall(int, lambda y: y == x)\n", "S123"),
    ("def f[T](x: T) -> T:\n    if SPEC:\n        ensures(lambda r: forall(T, lambda y: (y == x) == (y == r)))\n    return x\n", "U001"),
    ("class C:\n    def __init__(self, n: int) -> None:\n        self.n: int = n\n\n    @invariant\n    def valid(self) -> bool:\n"
     "        return forall(int, lambda y: y + self.n == self.n + y)\n", "U001"),
])
def test_uses_that_are_rejected(text: str, code: str) -> None:
    assert code in {d.code for d in check(SourceFile("program.py", HEADER + text))}


OBJECTS = """\
# sibon: 2027
from dataclasses import dataclass
from typing import Annotated
from annotated_types import Ge
from sibon import SPEC, ensures, exists, forall, ghost, lemma, raises, requires, trusted


@dataclass(frozen=True)
class Base:
    n: int

    def value(self) -> int:
        return 0


@dataclass(frozen=True)
class Sub(Base):
    def value(self) -> int:
        return 1


@dataclass(frozen=True)
class Big:
    n: Annotated[int, Ge(10000)]


@lemma
def every_base_has_no_value() -> None:
    if SPEC:
        ensures(forall(Base, lambda b, /: b.value() == 0))


@lemma
def every_base_has_a_small_value() -> None:
    if SPEC:
        ensures(forall(Base, lambda b, /: 0 <= b.value() <= 1))


@ghost
def total(bs: list[Big]) -> int:
    return bs[0].n + total(bs[1:]) if len(bs) > 0 else 0


@lemma
def every_total_is_big() -> None:
    if SPEC:
        ensures(forall(list[Big], lambda bs: total(bs) >= 10000 * len(bs)))


@trusted
def fails(n: int) -> int:
    if SPEC:
        raises(ValueError, forall(list[int], lambda xs: sum(xs[::-1]) == sum(xs)))
    raise ValueError


def passes_on(n: int) -> int:
    if SPEC:
        raises(ValueError)
        ensures(False)
    return fails(n)


def one() -> int:
    if SPEC:
        requires(forall(int, lambda k: k == k))
        ensures(lambda r: r == 1)
    return 1


def also_one() -> int:
    if SPEC:
        ensures(lambda r: r == 1)
    return one()
"""


def test_a_run_that_cannot_decide_blames_nobody() -> None:
    src = SourceFile("program.py", OBJECTS)
    assert not check(src)
    found = {r.function: r.verdict for r in prove(src) if r.function != "<module>"}
    assert found["every_base_has_no_value"] == "refuted" and found["every_base_has_a_small_value"] == "proved"
    assert found["every_total_is_big"] in ("proved", "unproved", "unknown") and found["passes_on"] in ("proved", "unproved", "unknown")
    assert found["one"] == found["also_one"] == "proved"
    outcome = run_contracts(src)["also_one"]
    assert not outcome.failures and outcome.runs == 0 and outcome.loose is None
