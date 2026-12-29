"""The examples and the output that the documentation shows are real."""
import re
from pathlib import Path

import pytest

from sibon.guard import BrokenContract, guarded
from sibon.tool.cli import main

ROOT = Path(__file__).parents[2]
PAGES = [ROOT / name for name in ("README.md", "README.zh.md", "CHANGELOG.md", "docs/reference.md", "docs/limits.md", "docs/soundness.md",
                               "examples/README.md")]
FENCE = re.compile(r"^```(\w+)\n(.*?)^```$", re.DOTALL | re.MULTILINE)


def blocks(page: Path, language: str) -> list[str]:
    return [text for kind, text in FENCE.findall(page.read_text(encoding="utf-8")) if kind == language]


@pytest.mark.parametrize("name", ["README.md", "README.zh.md"])
def test_quick_start(name: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]) -> None:
    page = ROOT / name
    module, use = blocks(page, "python")
    first, second = blocks(page, "console")
    (change,) = re.findall(r"`(return [^`]*)`", page.read_text(encoding="utf-8"))
    monkeypatch.chdir(tmp_path)
    source = Path("seats.py")

    source.write_text(module)
    assert main(["check", "seats.py"]) == 1
    shown = capsys.readouterr()
    assert first == "$ sibon check seats.py\n" + shown.err + shown.out

    source.write_text(module.replace("return people // per_row + 1", change))
    assert main(["check", "seats.py"]) == 0
    shown = capsys.readouterr()
    assert second == "$ sibon check seats.py\n" + shown.err + shown.out

    monkeypatch.syspath_prepend(str(tmp_path))  # pyright: ignore[reportUnknownMemberType]
    from seats import rows_needed  # type: ignore[import-not-found]  # pyright: ignore

    assert "from seats import rows_needed" in use
    assert guarded(rows_needed)(10, 4) == 3     # pyright: ignore[reportUnknownArgumentType]
    with pytest.raises(BrokenContract, match="requires people >= 0 and per_row > 0"):
        guarded(rows_needed)(10, 0)             # pyright: ignore[reportUnknownArgumentType]


REFERENCE = blocks(ROOT / "docs" / "reference.md", "python")


@pytest.mark.parametrize("text", REFERENCE, ids=[f"block{i}" for i in range(len(REFERENCE))])
def test_reference_examples_are_proved(text: str, tmp_path: Path) -> None:
    path = tmp_path / "block.py"
    path.write_text(text)
    assert main(["check", str(path)]) == 0


def test_every_example_is_proved(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["check", str(ROOT / "examples")]) == 0
    assert "unproved" not in capsys.readouterr().err


@pytest.mark.parametrize("page", PAGES, ids=lambda p: p.name)
def test_links_lead_to_files(page: Path) -> None:
    targets = re.findall(r"\]\(([^)#\s]+)\)", page.read_text(encoding="utf-8"))
    assert [t for t in targets if "://" not in t and not (page.parent / t).exists()] == []


def test_every_example_is_listed() -> None:
    folder = ROOT / "examples"
    text = (folder / "README.md").read_text(encoding="utf-8")
    assert [p.name for p in folder.iterdir() if not p.name.startswith("_") and p.name != "README.md" and f"({p.name})" not in text] == []


PLAYLIST = """\
# sibon: 2027
from sibon import mutating


class Playlist:
    def __init__(self, limit: int) -> None:
        self.limit: int = limit
        self.songs: list[str] = []

    def titles(self) -> list[str]:
        return self.songs[:]

    @mutating
    def add(self, title: str) -> None:
        if title in self.songs or len(self.songs) >= self.limit:
            raise ValueError(title)
        self.songs.append(title)

    @mutating
    def remove(self, title: str) -> None:
        if title not in self.songs:
            raise KeyError(title)
        self.songs.pop(self.songs.index(title))
"""


def test_rules_of_the_guide(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]) -> None:
    (rules,) = [b for b in blocks(ROOT / "src/sibon/skill.md", "python") if "from playlist import" in b]
    monkeypatch.chdir(tmp_path)
    Path("rules.py").write_text(rules)
    Path("playlist.py").write_text(PLAYLIST)
    assert main(["check", "rules.py"]) == 0 and main(["test", "rules.py"]) == 0
    assert "3 proved" in capsys.readouterr().err
    Path("playlist.py").write_text(PLAYLIST.replace("title in self.songs or ", ""))
    assert main(["test", "rules.py"]) == 1
    shown = capsys.readouterr().out
    assert "playlist = Playlist(" in shown and "no_song_twice(playlist, " in shown
