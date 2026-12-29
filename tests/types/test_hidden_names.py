"""`old` and `done` speak about the variables of the function, so no other variable with the name can be there."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check

PROGRAM = """\
# sibon: 2027
from sibon import SPEC, Mut, done, ensures, invariant, old


def add(n: Mut[list[int]], ms: list[list[int]]) -> list[int]:
    if SPEC:
        ensures({promise})
    n.append(1)
    return n[:]


def count(ms: list[list[int]]) -> int:
    k = 0
    xs = [1, 2]
    for _ in xs:
        if SPEC:
            invariant({invariant})
        k += 1
    return k
"""


@pytest.mark.parametrize(("promise", "invariant", "name"), [
    ("all(n == old(n) for n in ms)", "True", "n"),
    ("lambda n: n == old(n)", "True", "n"),
    ("all(len(m) >= 0 and len(old(n)) >= 0 for n in ms for m in [n])", "True", "n"),
    ("True", "all(len(done(xs)) <= 2 for xs in ms)", "xs"),
])
def test_a_hidden_variable_is_reported(promise: str, invariant: str, name: str) -> None:
    found = check(SourceFile("program.py", PROGRAM.format(promise=promise, invariant=invariant)))
    assert [(d.code, d.message.partition(" is ")[0]) for d in found] == [("S424", f"`{name}`")]


@pytest.mark.parametrize("promise", ["lambda r: r == old(n) + [1]", "all(m == m for m in ms) and n == old(n) + [1]", "len(old([n for n in ms])) == len(ms)"])
def test_other_names_are_free(promise: str) -> None:
    assert not check(SourceFile("program.py", PROGRAM.format(promise=promise, invariant="k == len(done(xs))")))
