"""Runs that start from objects as calls of their methods leave them."""
from __future__ import annotations

from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, run_contracts

STORE = """# sibon: 2027
from sibon import SPEC, ensures, mutating, old, raises


class Store:
    def __init__(self) -> None:
        self.free: dict[str, int] = {}
        self.held: dict[str, tuple[str, int]] = {}

    @mutating
    def receive(self, sku: str, units: int) -> None:
        if SPEC:
            raises(ValueError, units <= 0)
        if units <= 0:
            raise ValueError("units")
        self.free[sku] = self.free.get(sku, 0) + units

    @mutating
    def reserve(self, order: str, sku: str, units: int) -> None:
        if SPEC:
            raises(ValueError)
        if units <= 0 or order in self.held or self.free.get(sku, 0) < units:
            raise ValueError("order")
        self.free[sku] = self.free.get(sku, 0) - units
        self.held[order] = (sku, units)

    @mutating
    def cancel(self, order: str) -> None:
        if SPEC:
            raises(KeyError, order not in self.held)
            {promise}
        if order not in self.held:
            raise KeyError(order)
        sku, units = self.held.pop(order)
        {body}
"""
RIGHT = "self.free[sku] = self.free.get(sku, 0) + units"
PROMISE = "ensures(sum(self.free.values()) == old(sum(self.free.values()) + self.held[order][1]))"


def source(promise: str = PROMISE, body: str = RIGHT) -> SourceFile:
    src = SourceFile("store.py", STORE.replace("{promise}", promise).replace("{body}", body))
    assert [d.render() for d in check(src)] == []
    return src


def test_methods_run_on_objects_that_fit() -> None:
    outcomes = run_contracts(source(), None)
    for name in ("Store.receive", "Store.reserve", "Store.cancel"):
        outcome = outcomes[name]
        assert outcome.runs is not None and outcome.runs - outcome.raised > 300 and not outcome.failures


def test_an_example_is_a_program_that_fails() -> None:
    src = source(body="self.free[sku] = units")
    (_, example), = run_contracts(src, ["Store.cancel"])["Store.cancel"].failures
    assert example.reached is True and "Store(free=" not in example.call
    *steps, last = example.call.split("; ")
    assert steps[0] == "store = Store()" and len(steps) <= 5 and last.startswith("store.cancel(")
    namespace: dict[str, object] = {}
    exec(src.text, namespace)
    exec("\n".join([*steps, "before = sum(store.free.values()) + store.held[" + last.removeprefix("store.cancel(").removesuffix(")") + "][1]", last,
                    "assert sum(store.free.values()) != before"]), namespace)


def test_objects_that_no_calls_make(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    src = source(promise="ensures(sum(self.free.values()) > 0)")
    (_, example), = run_contracts(src, ["Store.cancel"])["Store.cancel"].failures
    assert example.reached is False                             # units are never negative, but nothing says so
    file = tmp_path / "store.py"
    file.write_text(src.text)
    main(["test", "--fn", "Store.cancel", str(file)])
    assert "    no calls were found that lead to such an object; if it cannot exist, say so in an `@invariant`" in capsys.readouterr().out.splitlines()


def test_fields_that_anyone_can_set() -> None:
    src = SourceFile("box.py", "# sibon: 2027\nfrom dataclasses import dataclass\nfrom sibon import SPEC, ensures\n\n@dataclass\nclass Box:\n    n: int\n"
                     "    def size(self) -> int:\n        if SPEC:\n            ensures(lambda r: r >= 0)\n        return self.n\n")
    (_, example), = run_contracts(src, ["Box.size"])["Box.size"].failures
    assert example.reached is None and example.call == "Box.size(Box(n=-1))"


def test_functions_that_never_return(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "m.py"
    file.write_text("# sibon: 2027\nfrom sibon import SPEC, ensures, raises\n\ndef f(n: int) -> int:\n    if SPEC:\n        raises(ValueError)\n"
                    "        ensures(lambda r: r * r * r == n)\n    if n != 123456789:\n        raise ValueError(\"n\")\n    return 497 + n % 2\n")
    main(["check", str(file)])
    assert "ended with an exception" in capsys.readouterr().out


HEADER = "# sibon: 2027\nfrom collections.abc import Callable\nfrom sibon import SPEC, ensures, mutating, raises, trusted\n\n"


@pytest.mark.parametrize(("text", "function", "reached", "call"), [
    ("""
class Box:                                      # nobody can make one
    def __init__(self) -> None:
        if SPEC:
            raises(ValueError)
        self.x: int = 0
        raise ValueError("no")

    def get(self) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        return self.x
""", "Box.get", False, "Box.get(Box(x="),
    ("""
class Box:
    def __init__(self) -> None:
        self.x: int = 0


class Wrap:                                     # its constructor needs an object that calls have to make
    def __init__(self, box: Box) -> None:
        self.y: int = box.x

    def get(self) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        return self.y
""", "Wrap.get", None, "Wrap.get(Wrap(y="),
    ("""
@trusted
def zero() -> int:
    return 0


class Box:                                      # its value depends on an answer that is made up
    def __init__(self) -> None:
        self.x: int = zero()

    def get(self) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        return self.x
""", "Box.get", None, "Box.get(Box(x="),
    ("""
class Box:                                      # the other argument is what matters
    def __init__(self) -> None:
        self.x: int = 0

    def size(self, s: str) -> int:
        if SPEC:
            ensures(lambda r: r < 2)
        return len(s)
""", "Box.size", True, "box = Box(); box.size('aa')"),
    ("""
class Class:
    def __init__(self) -> None:
        self.x: int = 0

    async def get(self) -> int:
        if SPEC:
            ensures(lambda r: r > 0)
        return self.x
""", "Class.get", True, "class_ = Class(); await class_.get()"),
    ("""
class Box:
    def __init__(self) -> None:
        self.x: int = 0

    @mutating
    async def set(self) -> None:
        self.x = 1

    def get(self) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        return self.x
""", "Box.get", True, "box = Box(); await box.set(); box.get()"),
    ("""
class Box:
    def __init__(self) -> None:
        self.x: int = 0

    def apply(self, f: Callable[[int], int]) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        return self.x
""", "Box.apply", False, "Box.apply(Box(x="),
])
def test_whether_calls_make_the_object(text: str, function: str, reached: bool | None, call: str) -> None:
    src = SourceFile("m.py", HEADER + text)
    assert [d.render() for d in check(src)] == []
    (_, example), = run_contracts(src, [function])[function].failures
    assert example.reached is reached and example.call.startswith(call)


def test_methods_that_take_long() -> None:
    src = SourceFile("m.py", HEADER + """
class Box:
    def __init__(self) -> None:
        self.x: int = 0

    @mutating
    def turn(self) -> None:
        for i in range(3000):
            self.x = i

    def size(self, s: str) -> int:
        if SPEC:
            ensures(lambda r: r >= 0)
        return len(s)
""")
    outcome = run_contracts(src, ["Box.size"])["Box.size"]
    assert outcome.reason is None and not outcome.failures and outcome.raised == 0


def test_errors_that_calls_lead_to_come_first(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "store.py"
    file.write_text(source(promise="ensures(sum(self.free.values()) > 0)").text + """
    def lend(self, sku: str) -> int:
        return 10 // self.free[sku] if sku in self.free else 0
""")
    for command in ("check", "test"):
        assert main([command, str(file)]) == 1
        lines = capsys.readouterr().out.splitlines()
        assert "store = Store(); store.receive(" in lines[1] and "ZeroDivisionError" in lines[1]
        assert not any("no calls were found that lead" in line for line in lines)
    assert lines[-1].startswith("fix these errors first; ") and lines[-1].endswith(": Store.cancel")          # `check` proves it


def test_open_goals_are_no_errors(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "sums.py"
    file.write_text("# sibon: 2027\nfrom sibon import SPEC, ensures\n\n\ndef f(xs: list[int]) -> int:\n    if SPEC:\n"
                    "        ensures(lambda r: r == sum(xs) * 3)\n    total = 0\n    for i in range(len(xs)):\n"
                    "        total += xs[-1 - i] * 3\n    return total\n")
    assert main(["check", str(file)]) in (1, 3)
    assert capsys.readouterr().err.rstrip().endswith("; no calls of public functions were found that fail")
    assert main(["test", str(file)]) == 0
    assert capsys.readouterr().err.startswith("1 function: ")


def test_private_functions_can_rely_on_their_callers(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    text = """# sibon: 2027
def _part(xs: list[int], n: int) -> int:
    return xs[n] // n


def part(xs: list[int], n: int) -> int:
    return _part(xs, n) if 0 < n < len(xs) else 0
"""
    file = tmp_path / "parts.py"
    file.write_text(text)
    assert main(["check", str(file)]) == 1
    shown = capsys.readouterr()
    assert "`_part` is private" in shown.out and "fix these errors first" not in shown.out
    assert "1 refuted, but not by calls of public functions" in shown.err
    file.write_text(text.replace("0 < n", "0 <= n"))
    assert main(["check", str(file)]) == 1
    lines = capsys.readouterr().out.splitlines()
    assert "part relies on something that is not true" in lines[0] and "part([0], 0): raises ZeroDivisionError" in lines[1]
    assert len(lines) == 3 and lines[-1].endswith("shows, in _part")
    file.write_text(text.replace("0 < n", "0 <= n").replace("_part(xs, n) if", "_middle(xs, n) if") + """

def _middle(xs: list[int], n: int) -> int:
    return _part(xs, n)
""")
    assert main(["check", str(file)]) == 1
    assert "    part([0], 0): raises ZeroDivisionError" in capsys.readouterr().out
