"""Answers that are kept between runs, and that they change nothing but the time."""
import os
import sqlite3
from collections.abc import Sequence
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.stages import forget
from sibon.tool.vc import cache, solver

PROGRAM = '''\
# sibon: 2027
from sibon import SPEC, ensures


def double(n: int) -> int:
    if SPEC:
        ensures(lambda r: r == n * 2)
    return n + n
'''


@pytest.fixture
def asked(monkeypatch: pytest.MonkeyPatch) -> list[str]:
    """The queries that reach the solver."""
    queries: list[str] = []
    ask = solver.run

    def counted(text: str) -> tuple[solver.Answer, bool]:
        queries.append(text)
        return ask(text)

    monkeypatch.setattr(solver, "run", counted)
    return queries


@pytest.fixture
def program(tmp_path: Path) -> Path:
    path = tmp_path / "program.py"
    path.write_text(PROGRAM)
    return path


def checked(path: Path, *options: str) -> int:
    forget()                                    # as in another process
    return main(["check", *options, str(path)])


def stored() -> Path:
    return cache.directory() / "answers.sqlite"


def test_the_second_run_does_not_ask(program: Path, asked: list[str]) -> None:
    assert checked(program) == 0 and asked
    asked.clear()
    assert checked(program) == 0 and not asked
    assert checked(program, "--no-cache") == 0 and asked


def test_a_change_is_asked_again(program: Path, asked: list[str]) -> None:
    assert checked(program) == 0
    asked.clear()
    program.write_text(PROGRAM.replace("n + n", "n + n + 1"))
    assert checked(program) == 1 and asked


def test_another_version_of_the_solver_is_asked_again() -> None:
    with cache.opened("4.1") as old:
        assert old is not None
        old.add({"query": "proved"})
        assert old.find(["query"]) == {"query": "proved"}
    with cache.opened("4.2") as new:
        assert new is not None and new.find(["query"]) == {}


def test_what_depends_on_the_machine_is_not_kept(program: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def crashes(_: str) -> tuple[solver.Answer, bool]:
        return "unknown", False

    with monkeypatch.context() as patch:
        patch.setattr(solver, "run", crashes)
        assert checked(program) == 3
    assert checked(program) == 0


@pytest.mark.parametrize("damage", ["text", "answer", "table", "directory"])
def test_a_damaged_cache_is_not_used(program: Path, damage: str) -> None:
    assert checked(program) == 0
    if damage == "text":
        stored().write_bytes(b"not a database, but long enough to look like something" * 100)
    elif damage == "directory":
        stored().unlink()
        stored().parent.rmdir()
        stored().parent.write_text("a file")
    else:
        with sqlite3.connect(stored()) as connection:
            connection.execute("UPDATE answers SET answer = 'yes'" if damage == "answer" else "ALTER TABLE answers DROP COLUMN day")
        connection.close()
    assert checked(program) == 0


def test_old_answers_are_removed() -> None:
    with cache.opened("4") as store:
        assert store is not None
        store.today -= cache.KEPT_DAYS + 1
        store.add({"old": "proved"})
        store.today += cache.KEPT_DAYS
        store.add({"recent": "proved"})
    with cache.opened("4") as store:
        assert store is not None and store.find(["old", "recent"]) == {"recent": "proved"}


def test_the_same_question_is_asked_once(asked: list[str]) -> None:
    texts: Sequence[str] = ["(assert false)(check-sat)", "(assert true)(check-sat)", "(assert false)(check-sat)"]
    assert solver.solve_all(texts) == ["proved", "unproved", "proved"]
    assert len(asked) == 2


def test_the_place_can_be_chosen(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path))
    assert cache.directory() == Path(os.environ["SIBON_CACHE_DIR"])
    monkeypatch.delenv("SIBON_CACHE_DIR")
    assert cache.directory() == tmp_path / "sibon"
