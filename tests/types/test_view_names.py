"""`keys`, `values` and `items` of a dictionary are views, and those of a class of the program are methods like any other."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

BOX = """\
# sibon: 2027
from sibon import mutating


class Box:
    def __init__(self) -> None:
        self.entries: dict[int, str] = {}

    def keys(self) -> list[int]:
        return sorted(self.entries)

    def values(self) -> int:
        return len(self.entries)

    @mutating
    def items(self) -> dict[int, str]:
        self.entries[0] = ""
        return {1: "a"}


class Shelf:
    def __init__(self) -> None:
        self.box = Box()
        self.plain: dict[int, str] = {}


"""


def codes(body: str) -> list[str]:
    program = BOX + "def f(shelf: Shelf, boxes: list[Box], d: dict[int, str]) -> object:\n" + "".join(f"    {line}\n" for line in body.split("\n"))
    return [d.code for d in check(SourceFile("program.py", program.replace("-> object", "-> int")))]


@pytest.mark.parametrize("body", [
    "names = shelf.box.keys()\nreturn len(names) + sum(names)",
    "return shelf.box.values() + boxes[0].values()",
    "return sum(k for k in shelf.box.keys()) + len(list(shelf.box.keys()))",
    "for k in shelf.box.keys():\n    if k in shelf.plain.keys():\n        return k\nreturn 0",
    "return len([k for k, v in shelf.plain.items() if v != ''])",
    "box = Box()\nmade = box.items()\nreturn len(made) + len([k for k in made.keys()])",
    "return max((b.values() for b in boxes), default=0)",
])
def test_methods_with_the_names_of_views(body: str) -> None:
    assert codes(body) == []


@pytest.mark.parametrize("body", ["v = d.values()\nreturn 0", "v = shelf.plain.keys()\nreturn 0", "return len((d.items(), 1))"])
def test_a_view_is_not_stored(body: str) -> None:
    assert codes(body) == ["S115"]


def test_the_method_is_what_is_proved() -> None:
    program = BOX.replace("import mutating", "import SPEC, ensures, mutating") + """\
def f(shelf: Shelf) -> int:
    if SPEC:
        ensures(lambda r: r == len(shelf.box.entries))
    return shelf.box.values()
"""
    src = SourceFile("program.py", program)
    assert not check(src)
    assert {r.function: r.verdict for r in prove(src, {"f"})}["f"] == "proved"
