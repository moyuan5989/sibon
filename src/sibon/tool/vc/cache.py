"""Answers of the solver, from this run and from earlier ones.

The key is a hash of the solver's version and the whole query, so an answer is used only for the same question. Whoever
can write to the file can make a goal look proved. So it is not in the project, where a repository could bring its own, and
`--no-cache` asks the solver again. The same question is asked only once in a run.
"""
from __future__ import annotations

import hashlib
import os
import sqlite3
import time
from collections.abc import Generator, Iterable, Mapping
from contextlib import closing, contextmanager
from pathlib import Path

DAY = 24 * 60 * 60
KEPT_DAYS = 30                              # how long an answer stays that nobody asks for
_LAYOUT = "CREATE TABLE IF NOT EXISTS answers (key BLOB PRIMARY KEY, answer TEXT NOT NULL, day INTEGER NOT NULL) WITHOUT ROWID"


def directory() -> Path:
    if chosen := os.environ.get("SIBON_CACHE_DIR"):
        return Path(chosen)
    return Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "sibon"


class Cache:
    """A table of answers in a file. If the file cannot be used, the table is empty and stays so."""

    def __init__(self, connection: sqlite3.Connection, version: str) -> None:
        self.connection = connection
        self.version = version.encode()
        self.today = int(time.time()) // DAY

    def key(self, text: str) -> bytes:
        return hashlib.sha256(self.version + b"\0" + text.encode()).digest()

    def find(self, texts: Iterable[str]) -> dict[str, str]:
        found: dict[str, str] = {}
        try:
            with self.connection:
                for text in texts:
                    key = self.key(text)
                    row = self.connection.execute("SELECT answer, day FROM answers WHERE key = ?", (key,)).fetchone()
                    if row is not None:
                        found[text] = row[0]
                        if row[1] != self.today:
                            self.connection.execute("UPDATE answers SET day = ? WHERE key = ?", (self.today, key))
        except sqlite3.Error:
            pass
        return found

    def add(self, answers: Mapping[str, str]) -> None:
        try:
            with self.connection:
                self.connection.executemany("INSERT OR REPLACE INTO answers VALUES (?, ?, ?)",
                                            [(self.key(text), answer, self.today) for text, answer in answers.items()])
        except sqlite3.Error:
            pass


@contextmanager
def empty() -> Generator[Cache]:
    """A table that lasts only as long as this run."""
    with closing(sqlite3.connect(":memory:")) as connection:
        connection.execute(_LAYOUT)
        yield Cache(connection, "")


@contextmanager
def opened(version: str) -> Generator[Cache | None]:
    """The answers for one version of the solver. None if there is no place for them."""
    try:
        place = directory()
        place.mkdir(parents=True, exist_ok=True)
        connection = sqlite3.connect(place / "answers.sqlite", timeout=10)
    except (OSError, RuntimeError, sqlite3.Error):
        yield None
        return
    with closing(connection):
        cache = Cache(connection, version)
        try:
            with connection:
                connection.execute(_LAYOUT)
                connection.execute("DELETE FROM answers WHERE day < ?", (cache.today - KEPT_DAYS,))
        except sqlite3.Error:
            yield None
            return
        yield cache
