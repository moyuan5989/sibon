"""Exceptions of `raise` statements that no clause declares."""
from __future__ import annotations

import time
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, effects, prove, run_contracts
from sibon.tool.types.escapes import Exits, escapes

START = """# sibon: 2027
from dataclasses import dataclass, field
from sibon import SPEC, Mut, ensures, mutating, raises, trusted
from sibon.aio import gather


class AppError(Exception):
    pass


class NotFound(AppError):
    pass


def find(d: dict[str, int], k: str) -> int:
    if SPEC:
        ensures(lambda r: r == d[k])
    if k not in d:
        raise NotFound()
    return d[k]


"""


def proofs(text: str) -> dict[str, tuple[str, tuple[str, ...], list[str]]]:
    src = SourceFile("m.py", START + text)
    assert [d.render() for d in check(src)] == []
    return {r.function: (r.verdict, r.escapes, [o.goal.kind for o in r.open]) for r in prove(src)}


FUNCTIONS: list[tuple[str, tuple[str, tuple[str, ...], list[str]]]] = [
    # calls pass them on, and handlers stop them
    ("def f(d: dict[str, int]) -> int:\n    return find(d, 'a') + find(d, 'b')\n", ("proved", ("NotFound",), [])),
    ("def f(d: dict[str, int]) -> int:\n    try:\n        return find(d, 'a')\n    except AppError:\n        return 0\n", ("proved", (), [])),
    ("def f(d: dict[str, int]) -> int:\n    try:\n        return find(d, 'a')\n    except NotFound:\n        raise\n", ("proved", ("NotFound",), [])),
    ("def f(d: dict[str, int]) -> int:\n    try:\n        return find(d, 'a')\n    except NotFound:\n        raise ValueError('a')\n", ("proved", ("ValueError",), [])),
    ("def f(d: dict[str, int]) -> int:\n    try:\n        return find(d, 'a')\n    except NotFound:\n        return 1\n    except AppError:\n        raise\n",
     ("proved", (), [])),
    ("def f(n: int) -> int:\n    try:\n        raise AppError()\n    except NotFound:\n        return n\n", ("proved", ("AppError",), [])),
    ("def f(n: int) -> int:\n    x = 0\n    try:\n        if n > 0:\n            raise AppError()\n    finally:\n        x = 1\n    return x\n", ("proved", ("AppError",), [])),
    ("def f(n: int) -> int:\n    if n == 0:\n        raise AppError()\n    return f(n - 1) if n > 0 else 0\n", ("proved", ("AppError",), [])),
    # an operation is not a `raise` statement, also if it raises the same class
    ("def f(d: dict[str, int], k: str) -> int:\n    if k == '':\n        raise KeyError(k)\n    return d[k]\n", ("refuted", ("KeyError",), ["no KeyError"])),
    ("def f(d: dict[str, str], k: str) -> int:\n    if k == '':\n        raise KeyError(d[k])\n    return 0\n", ("refuted", ("KeyError",), ["no KeyError"])),
    ("def f(d: dict[str, int], k: str) -> int:\n    if SPEC:\n        raises(KeyError)\n    if k == '':\n        raise KeyError(k)\n    return d[k]\n", ("proved", (), [])),
    # what a clause declares is an obligation of every caller
    ("def g(n: int) -> int:\n    if SPEC:\n        raises(ValueError, n < 0)\n    if n < 0:\n        raise ValueError('n')\n    return n\n\n\n"
     "def f(n: int) -> int:\n    if n == 7:\n        raise ValueError('seven')\n    return g(n)\n", ("refuted", ("ValueError",), ["no ValueError"])),
    # it does not weaken a clause
    ("def f(n: int) -> int:\n    if SPEC:\n        raises(NotFound, n < 0)\n    if n == 5:\n        raise AppError()\n    if n < 1:\n        raise NotFound()\n    return n\n",
     ("refuted", ("AppError",), ["raises"])),
    ("def f(n: int) -> int:\n    if SPEC:\n        raises(AppError, n < 0)\n    if n < 1:\n        raise NotFound()\n    return n\n", ("refuted", (), ["raises"])),
    ("def f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r > n)\n    if n < 0:\n        raise AppError()\n    return n\n", ("refuted", ("AppError",), ["postcondition"])),
    # in a function without parameters, no argument can be to blame
    ("def f() -> int:\n    return find({'a': 1}, 'a')\n", ("proved", (), [])),
    ("def f() -> int:\n    return find({'a': 1}, 'b')\n", ("refuted", (), ["no NotFound"])),
    ("def f() -> int:\n    raise AppError()\n", ("proved", ("AppError",), [])),
    # `raise` in a handler lets out what this handler caught
    ("def g(n: int) -> int:\n    if SPEC:\n        raises(ValueError, n < 0)\n    if n < 0:\n        raise ValueError('n')\n    return n\n\n\n"
     "def f(n: int) -> int:\n    if n == 0:\n        raise ValueError('zero')\n    try:\n        return g(n)\n    except ValueError:\n        raise\n", ("proved", ("ValueError",), [])),
    ("def f(n: int) -> int:\n    try:\n        if n < 0:\n            raise ValueError('n')\n    except ValueError:\n        try:\n            raise\n        except ValueError:\n"
     "            return 0\n    return n\n", ("proved", (), [])),
    ("def f(d: dict[str, int], n: int) -> int:\n    try:\n        if n < 0:\n            raise KeyError('n')\n    except KeyError:\n        raise\n    return d['a']\n",
     ("refuted", ("KeyError",), ["no KeyError"])),
    # in a comprehension it must not be raised
    ("def f(d: dict[str, int], ks: list[str]) -> list[int]:\n    return [find(d, k) for k in ks]\n", ("refuted", (), ["no NotFound"])),
    ("def f(d: dict[str, int], ks: list[str]) -> list[int]:\n    return [find(d, k) for k in ks if k in d]\n", ("proved", (), [])),
    # nothing has changed when it is raised
    ("def f(xs: Mut[list[int]], n: int) -> None:\n    xs.append(n)\n    if n < 0:\n        raise AppError()\n", ("refuted", ("AppError",), ["raises"])),
    ("def f(xs: Mut[list[int]], d: dict[str, int]) -> None:\n    xs.append(1)\n    xs.append(find(d, 'a'))\n", ("refuted", ("NotFound",), ["raises"])),
    ("def f(xs: Mut[list[int]], d: dict[str, int]) -> None:\n    xs.append(find(d, 'a'))\n", ("proved", ("NotFound",), [])),
]


@pytest.mark.parametrize(("text", "expected"), FUNCTIONS)
def test_a_function(text: str, expected: tuple[str, tuple[str, ...], list[str]]) -> None:
    assert proofs(text)["f"] == expected


def test_classes() -> None:
    found = proofs("""
class Shelf:
    def __init__(self, room: int) -> None:
        if room < 1:
            raise ValueError("room")
        self.room: int = room
        self.items: list[int] = []

    @property
    def last(self) -> int:
        if len(self.items) == 0:
            raise AppError()
        return self.items[-1]

    @mutating
    def put(self, item: int) -> None:
        if len(self.items) >= self.room:
            raise NotFound()
        self.items.append(item)


def fill(n: int) -> int:
    shelf = Shelf(n)
    shelf.put(n)
    return shelf.last
""")
    assert {n: (v, e) for n, (v, e, _) in found.items() if n not in ("find", "<module>")} == {
        "Shelf.__init__": ("proved", ("ValueError",)), "Shelf.last": ("proved", ("AppError",)), "Shelf.put": ("proved", ("NotFound",)),
        "fill": ("proved", ("AppError", "NotFound", "ValueError"))}


def test_calls_that_run_together() -> None:
    found = proofs("""
async def one(d: dict[str, int]) -> int:
    return find(d, "a")


async def both(d: dict[str, int]) -> int:
    a, b = await gather(one(d), one(d))
    return a + b


async def neither(d: dict[str, int]) -> int:
    try:
        a, b = await gather(one(d), one(d))
        return a + b
    except NotFound:
        return 0
""")
    assert [found[n][:2] for n in ("one", "both", "neither")] == [("proved", ("NotFound",))] * 2 + [("proved", ())]


@pytest.mark.parametrize(("text", "code"), [
    ("def one(n: int) -> int:\n    if n < 0:\n        raise AppError()\n    return n\n\n\ndef f(xs: list[int]) -> list[int]:\n    return sorted(xs, key=one)\n", "S417"),
    ("def f(d: dict[str, int]) -> int:\n    n = 0\n    try:\n        n = 1\n    finally:\n        n = find(d, 'a')\n    return n\n", "S423"),
])
def test_where_nothing_can_be_raised(text: str, code: str) -> None:
    assert [d.code for d in check(SourceFile("m.py", START + text))] == [code]


@pytest.mark.parametrize("text", [
    "@trusted\ndef f(n: int) -> int:\n    raise AppError()\n",
    "def g(n: int) -> int:\n    if n < 0:\n        raise AppError()\n    return n\n\n\ndef f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r == g(n))\n    return n\n",
])
def test_what_still_needs_a_clause(text: str) -> None:
    verdict, escapes, _ = proofs(text)["f"]
    assert escapes == () and verdict != "proved"


def test_what_the_commands_say(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "m.py"
    file.write_text(START + "def f(d: dict[str, int]) -> int:\n    return find(d, 'a')\n")
    assert main(["check", str(file)]) == 0
    assert f"{file}: these raise exceptions that no `raises` declares: find (NotFound), f (NotFound)\n" in capsys.readouterr().err
    assert [*effects(SourceFile(str(file), file.read_text())).values()] == ["can raise NotFound"] * 2


def test_runs_tell_them_apart() -> None:
    src = SourceFile("m.py", START + "def f(d: dict[str, int], k: str) -> int:\n    if k == 'a':\n        raise KeyError(k)\n    return find(d, k) + d[k + 'x']\n")
    outcomes = run_contracts(src, ["find", "f"])
    assert not outcomes["find"].failures and outcomes["find"].raised
    (claim, _), = outcomes["f"].failures
    assert claim.kind == "no KeyError"


def test_generic_and_inherited_functions() -> None:
    found = proofs("""
def first[T](xs: list[T]) -> T:
    if len(xs) == 0:
        raise AppError()
    return xs[0]


def f(xs: list[int]) -> int:
    return first(xs)


@dataclass
class Base:
    n: int

    def checked(self) -> int:
        if self.n < 0:
            raise ValueError("n")
        return self.n


@dataclass
class Part(Base):
    def twice(self) -> int:
        return self.checked() * 2
""")
    assert {n: found[n][:2] for n in ("first", "f", "Base.checked", "Part.twice")} == {
        "first": ("proved", ("AppError",)), "f": ("proved", ("AppError",)), "Base.checked": ("proved", ("ValueError",)), "Part.twice": ("proved", ("ValueError",))}


def test_defaults_of_fields() -> None:
    found = proofs("""
class Part:
    def __init__(self) -> None:
        raise AppError()


@dataclass
class Whole:
    part: Part = field(default_factory=Part)


def f(n: int) -> int:
    whole = Whole()
    return n
""")
    assert found["f"][:2] == ("proved", ("AppError",))


def test_many_functions_in_a_row() -> None:
    n = 400
    exits = {str(i): Exits({(f"E{i}", ())}, {(str(i + 1), ())}) for i in range(n)}
    start = time.monotonic()
    assert len(escapes(exits, lambda name, exception: False)["0"]) == n
    assert time.monotonic() - start < 2


def test_names_of_imported_exceptions(tmp_path: Path) -> None:
    (tmp_path / "one.py").write_text("# sibon: 2027\nclass Bad(Exception):\n    pass\n\n\ndef one(n: int) -> int:\n    if n < 0:\n        raise Bad()\n    return n\n")
    (tmp_path / "two.py").write_text("# sibon: 2027\nfrom one import one\n\n\nclass Bad(Exception):\n    pass\n\n\ndef two(n: int) -> int:\n    return one(n)\n")
    file = tmp_path / "two.py"
    (note,) = effects(SourceFile(str(file), file.read_text())).values()
    assert note.startswith("can raise ") and "Bad" in note and "_" not in note, note


def test_an_exception_can_leave_a_rule_between_two_changes() -> None:
    text = """
def put(d: Mut[dict[str, int]], k: str) -> None:
    if k in d:
        raise AppError()
    d[k] = 0


def rule(d: Mut[dict[str, int]], k: str, l: str) -> None:
    put(d, k)
    put(d, l)
    assert k != l and l in d


def procedure(d: Mut[dict[str, int]], k: str, l: str) -> None:
    put(d, k)
    put(d, l)


def caller(d: Mut[dict[str, int]], k: str) -> None:
    n = len(d)
    try:
        rule(d, k, k)
    except AppError:
        assert len(d) == n


def careful(d: Mut[dict[str, int]], k: str) -> None:
    n = len(d)
    try:
        put(d, k)
    except AppError:
        assert len(d) == n
"""
    found = {name: verdict for name, (verdict, *_) in proofs(text).items() if name not in ("<module>", "find")}
    assert found == {"put": "proved", "rule": "proved", "procedure": "refuted", "caller": "refuted", "careful": "proved"}
    failing = {name for name, outcome in run_contracts(SourceFile("program.py", START + text)).items() if outcome.failures}
    assert failing == {"procedure", "caller"}
