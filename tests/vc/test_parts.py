"""Private methods without a contract are parts of the methods that call them, while an invariant of their object is broken."""
from __future__ import annotations

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.vc.verify import Report

SHELF = """\
# sibon: 2027
from __future__ import annotations

from sibon import SPEC, invariant, mutating


class Shelf:
    def __init__(self, step: int) -> None:
        if step <= 0:
            raise ValueError(step)
        self.step = step
        self.books: dict[str, int] = {}
        self.sizes: dict[int, int] = {}

    @invariant
    def positive(self) -> bool:
        return self.step > 0

    @invariant
    def counted(self) -> bool:
        return all(self.sizes[s] == len([h for h in self.books.values() if h // self.step == s]) for s in self.sizes)

    @invariant
    def kept(self) -> bool:
        return all(h // self.step in self.sizes for h in self.books.values())

    @invariant
    def used(self) -> bool:
        return all(self.sizes[s] > 0 for s in self.sizes)

    def _place(self, height: int) -> int:
        return height // self.step

    @mutating
    def _open(self, place: int) -> None:
        if place not in self.sizes:
            self.sizes[place] = 0

    @mutating
    def _leave(self, place: int) -> None:
        self.sizes[place] -= 1
        if self.sizes[place] == 0:
            del self.sizes[place]

    @mutating
    def add(self, name: str, height: int) -> None:
        if name in self.books:
            raise KeyError(name)
        self._open(self._place(height))
        self.sizes[self._place(height)] += 1
        self.books[name] = height

    @mutating
    def remove(self, name: str) -> None:
        height = self.books.pop(name)
        self._leave(self._place(height))

    def size(self, height: int) -> int:
        return self.sizes.get(self._place(height), 0)
""".replace("        height = self.books.pop(name)\n", "        if name not in self.books:\n            raise KeyError(name)\n        height = self.books.pop(name)\n")
OPEN = "        if place not in self.sizes:\n            self.sizes[place] = 0\n"
GONE = "        if self.sizes[place] == 0:\n            del self.sizes[place]\n"
POP = "        height = self.books.pop(name)\n"
COUNT = "        self.sizes[self._place(height)] += 1\n"
STORE = "        self.books[name] = height\n"
FIND = "        if name not in self.books:\n            raise KeyError(name)\n"
SIZE = "    def size(self, height: int) -> int:\n"


def reports(*changes: tuple[str, str], more: str = "") -> dict[str, Report]:
    text = SHELF
    for old, new in changes:
        assert text.count(old) == 1
        text = text.replace(old, new)
    src = SourceFile("program.py", text + more)
    assert not check(src)
    return {r.function.removeprefix("Shelf."): r for r in prove(src)}


def open_functions(found: dict[str, Report]) -> set[str]:
    return {n for n, r in found.items() if r.verdict != "proved"}


def test_helpers_in_the_middle_of_a_change() -> None:
    found = reports()
    assert not open_functions(found)
    assert found["_open"].part_of == ("Shelf.add",) and found["_leave"].part_of == ("Shelf.remove",)
    assert not found["_place"].part_of and not any(r.relies_on for r in found.values())


def test_groups_with_products_as_names() -> None:
    """`height // step * step` is a product of two unknowns, but no proof depends on what a product is."""
    text = SHELF.replace("// self.step", "// self.step * self.step").replace("import SPEC,", "import SPEC, ensures,") + """
    def count(self, height: int) -> int:
        if SPEC:
            ensures(lambda r: r == len([h for h in self.books.values() if h // self.step * self.step == self._place(height)]))
        return self.sizes.get(self._place(height), 0)
"""
    src = SourceFile("program.py", text)
    assert not check(src) and not open_functions({r.function: r for r in prove(src)})


@pytest.mark.parametrize("function, goal, old, new", [
    ("add", "class invariant", COUNT, ""),
    ("add", "class invariant", STORE, ""),
    ("add", "no KeyError", OPEN, "        pass\n"),
    ("remove", "class invariant", GONE, ""),
    ("remove", "class invariant", "        self.sizes[place] -= 1\n", "        self.sizes[place] -= 2\n"),
    ("add", "class invariant", OPEN, OPEN + "            if place > 2:\n                raise ValueError(place)\n"),
])
def test_errors_are_found_in_the_caller(function: str, goal: str, old: str, new: str) -> None:
    left = reports((old, new))[function].open
    assert left and left[0].goal.kind == goal and left[0].example is not None and left[0].example.reached


def test_a_public_method_in_the_middle_of_a_change() -> None:
    """It is right on its own, and what it does for this caller is looked up in its body."""
    found = reports((POP, POP + "        if self.size(height) < 1:\n            raise ValueError(height)\n"))
    assert not open_functions(found) and not found["size"].part_of


def test_a_method_with_a_contract_needs_the_invariant() -> None:
    left = reports((POP, POP + "        self.size(height)\n"), (SIZE, SIZE + "        if SPEC:\n            ensures(lambda r: r >= 0)\n"),
                   ("import SPEC,", "import SPEC, ensures,"))["remove"].open
    assert left and left[0].goal.kind == "class invariant" and left[0].example is not None and left[0].example.reached


def test_a_public_method_that_fails_in_the_middle_of_a_change() -> None:
    """Alone it is right, because the invariant says that the size is there. Here it is not yet."""
    asks = "\n    def count(self, name: str) -> int:\n        return self.sizes[self._place(self.books[name])] if name in self.books else 0\n"
    assert not open_functions(reports(more=asks))
    found = reports(("        self._open(self._place(height))\n", "        self.books[name] = height\n        self.count(name)\n        self._open(self._place(height))\n"), more=asks)
    assert open_functions(found) == {"add"} and found["add"].open[0].goal.kind == "no KeyError" and found["add"].open[0].example is not None


def test_an_example_is_made_by_calls_that_use_public_methods_in_a_change() -> None:
    """`_open` asks for a size while `used` is false. That is no error of `add`, so its calls can lead to an example for `remove`."""
    left = reports((OPEN, OPEN + "        self.size(place)\n"), (GONE, ""))["remove"].open
    assert left and left[0].goal.kind == "class invariant" and left[0].example is not None and left[0].example.reached


def test_an_error_of_a_helper_that_the_caller_declares() -> None:
    """The subscript fails in the helper of a helper, and the method says when."""
    found = reports((FIND, "        height = self._height(name)\n"), ("    def remove(self, name: str) -> None:\n", "    def remove(self, name: str) -> None:\n        if SPEC:\n            raises(KeyError, name not in self.books)\n"),
                    (POP, "        self.books.pop(name)\n"), ("import SPEC,", "import SPEC, raises,"), more="""
    def _height(self, name: str) -> int:
        return self._look(name)

    def _look(self, name: str) -> int:
        return self.books[name]
""")
    assert not open_functions(found) and found["_look"].part_of == ("Shelf.remove",)


@pytest.mark.parametrize("old, new", [(OPEN, OPEN + "        if SPEC:\n            assert False\n"), (COUNT, COUNT + "        if SPEC:\n            assert False\n")])
def test_nothing_contradictory_is_known(old: str, new: str) -> None:
    assert "add" in open_functions(reports((old, new)))


def test_every_caller_has_to_be_right() -> None:
    found = reports(more="""
    @mutating
    def prepare(self, height: int) -> None:
        self._open(self._place(height))
""")
    assert found["_open"].relies_on == ("Shelf.prepare",) and open_functions(found) == {"prepare"}


@pytest.mark.parametrize("more", [
    "\n\ndef open_it(shelf: Shelf) -> int:\n    return shelf._leave(1) or 0\n",
    "\n    @mutating\n    def both(self, other: Mut[Shelf]) -> None:\n        other._leave(1)\n",
    "\n    @mutating\n    def again(self) -> None:\n        self._leave(1)\n        self._leave(1)\n",
])
def test_an_error_of_its_own(more: str) -> None:
    """Another object has to satisfy its invariants, and a helper that fails for some caller is not proved by the others."""
    found = reports(("import SPEC,", "import SPEC, Mut,"), more=more.replace("shelf: Shelf) -> int:\n    return shelf._leave(1) or 0", "shelf: Mut[Shelf]) -> None:\n    shelf._leave(1)"))
    assert found["_leave"].verdict != "proved" or found["_leave"].relies_on


def test_helpers_of_helpers() -> None:
    found = reports((COUNT, "        self._count(height)\n"), more="""
    @mutating
    def _count(self, height: int) -> None:
        self.sizes[self._place(height)] += 1
""")
    assert not open_functions(found) and found["_count"].part_of == ("Shelf.add",)


def test_an_exception_of_a_helper() -> None:
    """The object is what the helper has made of it, so the caller can repair it."""
    text = "        try:\n            self._check(height)\n        except ValueError:\n            self.sizes = {h // self.step: self.sizes[h // self.step] for h in self.books.values()}\n            return\n"
    found = reports((COUNT, text + COUNT), more="""
    @mutating
    def _check(self, height: int) -> None:
        if height > 9:
            raise ValueError(height)
""")
    assert "add" not in open_functions(found) or all(o.goal.kind == "class invariant" and o.example is None for o in found["add"].open)


def test_a_contract_makes_a_method_stand_alone() -> None:
    found = reports(("    def _open(self, place: int) -> None:\n", "    def _open(self, place: int) -> None:\n        if SPEC:\n            ensures(place in self.sizes)\n"),
                    ("import SPEC,", "import SPEC, ensures,"))
    assert "_open" in open_functions(found) and not found["_open"].part_of


COUNTED = """\
# sibon: 2027
from sibon import implements, invariant, mutating


class Names:
    def __init__(self) -> None:
        self.books: dict[str, int] = {}

    @mutating
    def remove(self, name: str) -> None:
        del self.books[name]


@implements(Names)
class Counted:
    def __init__(self) -> None:
        self.books: dict[str, int] = {}
        self.size = 0

    @invariant
    def counted(self) -> bool:
        return self.size == len(self.books)

    def _names(self) -> Names:
        names = Names()
        names.books = self.books.copy()
        return names

    @mutating
    def _less(self) -> None:
        self.size -= 1

    @mutating
    def remove(self, name: str) -> None:
        del self.books[name]
        self._less()
"""


def test_the_model_of_the_old_object() -> None:
    """A helper that only computes something is the same function inside and outside of its callers."""
    src = SourceFile("counted.py", COUNTED)
    assert not check(src)
    found = {r.function: r for r in prove(src)}
    assert not open_functions(found) and "Counted._less" in found["Counted.remove"].parts
