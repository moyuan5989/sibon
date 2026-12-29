"""Generic type aliases: where they are written out, and what is wrong with a use or a definition."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = "# sibon: 2027\nfrom sibon import SPEC, Mut, ensures, forall\n\ntype Pair[T] = tuple[T, T]\ntype Id[T] = T\ntype Plain = int\n"


@pytest.mark.parametrize(("text", "message"), [
    ("def f(x: Pair) -> int:\n    return 0\n", "`Pair` needs one type argument, such as `Pair[int]`"),
    ("def f(x: Pair[int, str]) -> int:\n    return 0\n", "`Pair` needs one type argument, such as `Pair[int]`"),
    ("def f(x: Plain[int]) -> int:\n    return 0\n", "`Plain` takes no type arguments"),
    ("def f(x: Pair[Mut[int]]) -> int:\n    return 0\n", "`Mut[...]` is only for the outermost level of a parameter annotation"),
    ("type Loop[T] = tuple[T, Loop[T]]\n", "the type alias `Loop` refers to itself; use a frozen dataclass for recursive data"),
    ("type Key[T] = dict[T, int]\ndef f(x: Key[list[int]]) -> int:\n    return 0\n", "a dictionary key cannot have the mutable type `list[int]`"),
    ("type Either[T] = T | int\n", "`T` and `int` cannot be told apart at run time: `T` can stand for any type"),
    ("type Hides[Plain] = list[Plain]\n", "the type parameter `Plain` hides another `Plain`"),
])
def test_wrong_aliases(text: str, message: str) -> None:
    assert [d.message for d in check(SourceFile("program.py", HEADER + "\n\n" + text))] == [message]


def test_aliases_that_lead_back_to_each_other() -> None:
    found = check(SourceFile("program.py", HEADER + "type Ping[T] = tuple[T, Pong[T]]\ntype Pong[T] = tuple[T, Ping[T]]\n"))
    assert {d.code for d in found} == {"S404"} and "the type alias `Ping` refers to itself" in found[0].message


def test_a_variable_can_have_the_name_of_an_alias() -> None:
    text = """

def first(Id: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    return Id[0] if len(Id) > 0 else 0


def pairs() -> None:
    if SPEC:
        ensures(forall(Pair[int], lambda p: p[0] == p[1]))
"""
    src = SourceFile("program.py", HEADER + text)
    assert not check(src)
    assert {r.function: r.verdict for r in prove(src) if r.function != "<module>"} == {"first": "refuted", "pairs": "refuted"}
