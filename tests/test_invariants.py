"""Invariants of classes that nobody wrote down."""
import json
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, invariants, prove

STORE = """\
# sibon: 2027
from dataclasses import dataclass

from sibon import mutating


@dataclass
class Talk:
    room: str
    names: list[str]


class Plan:
    def __init__(self) -> None:
        self.rooms: dict[str, int] = {}
        self.talks: dict[str, Talk] = {}
        self.seats: dict[int, str] = {}
        self.last: int = 0

    @mutating
    def room(self, name: str, size: int) -> None:
        if name in self.rooms or size <= 0:
            raise ValueError(name)
        self.rooms[name] = size

    @mutating
    def talk(self, title: str, room: str) -> None:
        if room not in self.rooms or title in self.talks:
            raise ValueError(title)
        self.talks[title] = Talk(room, [])

    @mutating
    def book(self, title: str, name: str) -> int:
        if title not in self.talks:
            raise KeyError(title)
        self.last += 1
        self.talks[title].names.append(name)
        self.seats[self.last] = title
        return self.last

    def size(self, number: int) -> int:
        if number not in self.seats:
            raise KeyError(number)
        return self.rooms[self.talks[self.seats[number]].room]
"""
RULE = """\
# sibon: 2027
from sibon import Mut
from store import Plan


def a_seat_is_in_a_room(plan: Mut[Plan], title: str, name: str) -> None:
    number = plan.book(title, name)
    assert plan.size(number) > 0
"""


def verdicts(text: str, path: str = "store.py") -> dict[str, str]:
    src = SourceFile(path, text)
    assert check(src) == []
    return {r.function: r.verdict for r in prove(src)}


def test_keys_that_objects_refer_to() -> None:
    assert set(verdicts(STORE).values()) == {"proved"}
    claims = {f.claim for f in invariants(SourceFile("store.py", STORE))}
    assert claims == {"all(x0.room in self.rooms for x0 in self.talks.values())", "all(x0 in self.talks for x0 in self.seats.values())"}


def test_the_weaker_bound_if_the_stronger_one_can_be_broken() -> None:
    text = f"{STORE}\n    def share(self, room: str) -> int:\n        return 0 if room not in self.rooms else 100 // (self.rooms[room] + 1)\n"
    assert "all(x0 > 0 for x0 in self.rooms.values())" in {f.claim for f in invariants(SourceFile("store.py", text))}
    text = text.replace("size <= 0", "size < 0 or size == 987654")
    assert "all(x0 >= 0 for x0 in self.rooms.values())" in {f.claim for f in invariants(SourceFile("store.py", text))}


@pytest.mark.parametrize("method", [
    "    @mutating\n    def close(self, name: str) -> None:\n        if name in self.rooms:\n            del self.rooms[name]\n",
    "    @mutating\n    def move(self, title: str, room: str) -> None:\n        if title in self.talks:\n            self.talks[title].room = room\n",
])
def test_what_a_method_breaks_is_no_invariant(method: str) -> None:
    src = SourceFile("store.py", f"{STORE}\n{method}")
    assert not any("self.rooms for" in f.claim for f in invariants(src))
    report = next(r for r in prove(src) if r.function == "Plan.size")
    assert report.verdict == "refuted" and any(o.example is not None and o.example.reached for o in report.open)


def test_a_class_without_a_need() -> None:
    assert invariants(SourceFile("store.py", STORE[:STORE.index("    def size")])) == ()


@pytest.fixture
def project(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    monkeypatch.chdir(tmp_path)
    (tmp_path / "store.py").write_text(STORE)
    (tmp_path / "rules.py").write_text(RULE)
    return tmp_path


def test_a_rule_in_another_module(project: Path, capsys: pytest.CaptureFixture[str]) -> None:
    assert verdicts(RULE, "rules.py") == {"<module>": "proved", "a_seat_is_in_a_room": "proved"}
    assert main(["check", "store.py", "rules.py"]) == 0
    assert "store.py: the proofs use" in capsys.readouterr().err
    assert main(["check", "--suggest", "store.py"]) == 0
    assert "store.py: `all(x0 in self.talks for x0 in self.seats.values())` holds for every Plan" in capsys.readouterr().out
    assert main(["check", "--json", "store.py"]) == 0
    records = [json.loads(line) for line in capsys.readouterr().out.splitlines()]
    assert {r["class"] for r in records if r["schema"] == "sibon.invariant/1"} == {"Plan"}
    assert not any("_found_" in line for line in map(json.dumps, records))


def test_another_module_must_keep_what_the_proofs_use(project: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (project / "other.py").write_text("# sibon: 2027\nfrom sibon import Mut\nfrom store import Plan\n\n\n"
                                      "def clear(plan: Mut[Plan]) -> None:\n    plan.rooms = {}\n")
    assert main(["check", "other.py"]) == 1
    said = capsys.readouterr().out
    assert "`all(x0.room in self.rooms for x0 in self.talks.values())`" in said and "_found_" not in said
