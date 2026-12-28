"""What is left of a module for a person to read."""
from __future__ import annotations

import ast
import json
import subprocess
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.outline import Outlines
from sibon.tool.source import SourceFile

ROOT = Path(__file__).parents[1]
MODULE = """\
# sibon: 2027
from dataclasses import dataclass, field
from sibon import SPEC, assume, ensures, ghost, trusted

LIMIT = 3


@dataclass(frozen=True, slots=True)
class Box:
    n: int = field(default_factory=first)

    def __lt__(self, other: Box) -> bool:
        return self.n < other.n

    def twice(self) -> int:
        # a comment about the body
        return 2 * self.n


def first() -> int:
    return 1


def helper(n: int) -> int:
    return deeper(n)


def deeper(n: int) -> int:
    return n + 1


def f(n: int, plain: int) -> int:
    \"\"\"What it does.\"\"\"
    if SPEC:
        ensures(lambda r: r == helper(n) + plain)
    # how it does it
    m = _hidden(n)
    return m + plain


def plain(n: int) -> int:
    return n


def _hidden(n: int) -> int:
    if SPEC:
        ensures(lambda r: r == n + 1)
    return n + 1


@trusted
def outside() -> int:
    return id(LIMIT)


def believed(n: int) -> int:
    if SPEC:
        assume(n > 0)
    return n


def short(n: int) -> int: return n
"""


def shown(text: str) -> str:
    src = SourceFile("m.py", text)
    return Outlines([src]).of(src)


def test_what_is_kept() -> None:
    text = shown(MODULE)
    ast.parse(text)
    for kept in ("LIMIT = 3", "return self.n < other.n", "    return 1\n", "return deeper(n)", "return n + 1", "return id(LIMIT)", "assume(n > 0)",
                 "        ensures(lambda r: r == helper(n) + plain)\n    ...\n", '"""What it does."""', "def short(n: int) -> int: return n",
                 "    def twice(self) -> int:\n        ...\n", "def plain(n: int) -> int:\n    ...\n"):
        assert kept in text, kept
    for gone in ("a comment about the body", "2 * self.n", "how it does it", "_hidden"):
        assert gone not in text, gone


@pytest.mark.parametrize("path", sorted((ROOT / "conformance/proofs").glob("*.py")) + sorted((ROOT / "examples").rglob("*.py")), ids=lambda p: p.stem)
def test_an_outline_has_every_contract(path: Path) -> None:
    text = path.read_text(encoding="utf-8")
    if not text.startswith("# sibon"):
        return
    whole, left = ast.parse(text), ast.parse(shown(text))
    functions = {f"{getattr(c, 'name', '')}.{n.name}": n for c in (whole, *whole.body) for n in getattr(c, "body", []) if isinstance(n, ast.FunctionDef)}
    kept = {f"{getattr(c, 'name', '')}.{n.name}": n for c in (left, *left.body) for n in getattr(c, "body", []) if isinstance(n, ast.FunctionDef)}
    for name, node in functions.items():
        if name not in kept:
            assert name.rpartition(".")[2].startswith("_")
            continue
        assert ast.dump(node.args) == ast.dump(kept[name].args)
        clauses = [ast.dump(s) for s in node.body[:2] if isinstance(s, ast.If) and "ensures" in ast.dump(s)]
        assert all(c in [ast.dump(s) for s in kept[name].body] for c in clauses), name


@pytest.fixture
def repository(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    monkeypatch.chdir(tmp_path)
    (tmp_path / "m.py").write_text("# sibon: 2027\nfrom sibon import SPEC, ensures\n\n\ndef small(r: int) -> bool:\n    return r < 9\n\n\n"
                                   "def f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: small(r))\n    return 1\n")
    (tmp_path / "old.py").write_text("# sibon: 2027\ndef g(n: int) -> int:\n    return n\n")
    (tmp_path / "plain.py").write_text("print(1)\n")
    for args in (["init", "-q"], ["add", "."], ["-c", "user.name=t", "-c", "user.email=t@example.org", "commit", "-qm", "first"]):
        subprocess.run(["git", *args], check=True)
    return tmp_path


def test_against_a_revision(repository: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = repository / "m.py"
    text = file.read_text()
    file.write_text(text.replace("    return 1\n", "    k = 2\n    return k\n"))
    assert main(["contracts", "--against", "HEAD", "m.py"]) == 0 and capsys.readouterr().out == ""
    file.write_text(text.replace("r < 9", "r < 99"))                        # the contract of `f` means something else now
    assert main(["contracts", "--against", "HEAD", "m.py"]) == 1
    out = capsys.readouterr().out
    assert "-    return r < 9\n+    return r < 99\n" in out
    assert main(["contracts", "--against", "HEAD", "--json", "."]) == 1
    records = [json.loads(line) for line in capsys.readouterr().out.splitlines()]
    assert [bool(r["text"]) for r in records] == [True, False]


def test_removed_and_new_files(repository: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (repository / "old.py").rename(repository / "new.py")
    (repository / "plain.py").unlink()
    assert main(["contracts", "--against", "HEAD", "."]) == 1
    out = capsys.readouterr().out
    assert "-def g(n: int) -> int:" in out and "+def g(n: int) -> int:" in out and "print" not in out


def test_an_unknown_revision(repository: Path, capsys: pytest.CaptureFixture[str]) -> None:
    for revision in ("nothing", "--output=x"):
        assert main(["contracts", f"--against={revision}", "m.py"]) == 2
        assert "git has no revision" in capsys.readouterr().err


def test_methods_of_a_capability_are_not_proved() -> None:
    path = ROOT / "examples/reservations/dispatch.py"
    text = shown(path.read_text(encoding="utf-8"))
    assert text.count("  # relies on Warehouse.dispatch\n") == 1 and "raise NotImplementedError" in text


HEADER = "# sibon: 2027\nfrom dataclasses import dataclass\nfrom sibon import SPEC, ensures, trusted\n"
HOST = "from typing import Protocol\nfrom sibon import Capability\nclass Host(Capability, Protocol):\n    def get(self, n: int) -> int:\n        raise NotImplementedError\n"
READ = "@trusted\ndef read() -> int:\n    if SPEC:\n        ensures(lambda r: r > 0)\n    return 1\n\n"


def files(*texts: str) -> dict[str, str]:
    return dict(zip(texts[::2], texts[1::2], strict=True))


@pytest.mark.parametrize(("old", "new", "line"), [
    (files("m.py", HEADER + "from lib import small as little\ndef f() -> int:\n    if SPEC:\n        ensures(lambda r: little(r))\n    return 1\n",
           "lib.py", HEADER + "def small(n: int) -> bool:\n    return n < 9\n"),
     files("lib.py", HEADER + "def small(n: int) -> bool:\n    return n < 99\n"), "+    return n < 99"),
    (files("m.py", HEADER + "# \f\f\f\n#\ndef f() -> int: return 1\n\ndef g() -> int:\n    return 1\n"),
     files("m.py", HEADER + "# \f\f\f\n@trusted\ndef f() -> int: return 1\n\ndef g() -> int:\n    return 1\n"), "+@trusted"),
    (files("m.py", HEADER + "def f() -> int:\n    return 1\n", "other.py", HEADER), files("m.py", "def f() -> int:\n    return 1\n"), "-def f() -> int:"),
    (files("m.py", HEADER + "def f(\n    n: int\n) -> int: return 1\n"), files("m.py", HEADER + "def f(\n    n: int\n) -> str: return ''\n"), "+) -> str: return ''"),
    (files("m.py", HEADER + "def f() -> str:\n    if SPEC:\n        ensures(lambda r: r == \"\"\"\n\n\n\"\"\")\n    return \"\\n\\n\\n\"\n"),
     files("m.py", HEADER + "def f() -> str:\n    if SPEC:\n        ensures(lambda r: r == \"\"\"\n\n\n\n\"\"\")\n    return \"\\n\\n\\n\\n\"\n"), "+"),
    (files("m.py", HEADER + READ + "def g() -> int:\n    return 1\n\ndef f() -> int:\n    k = g()\n    return k\n"),
     files("m.py", HEADER + READ + "def g() -> int:\n    return read()\n\ndef f() -> int:\n    k = g()\n    return k\n"), "+    ...  # relies on read"),
    (files("m.py", HEADER + "from lib import Host as H\ndef f(h: H, d: dict[int, int]) -> int:\n    return d.get(1, 2)\n", "lib.py", HEADER + HOST),
     files("m.py", HEADER + "from lib import Host as H\ndef f(h: H, d: dict[int, int]) -> int:\n    return h.get(1)\n"), "+    ...  # relies on Host.get"),
    (files("m.py", HEADER + "@dataclass(slots=True)\nclass A:\n    def _f(self) -> int:\n        if SPEC:\n            ensures(lambda r: r < 9)\n        return 1\n"),
     files("m.py", HEADER + "@dataclass(slots=True)\nclass A:\n    def _f(self) -> int:\n        if SPEC:\n            ensures(lambda r: r < 99)\n        return 1\n"),
     "+            ensures(lambda r: r < 99)"),
], ids=["an imported word", "form feeds", "no longer a module", "one line", "empty lines in a text", "a proof that trusts more", "a capability under another name", "a private method"])
def test_what_cannot_change_silently(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
                                     old: dict[str, str], new: dict[str, str], line: str) -> None:
    monkeypatch.chdir(tmp_path)
    for name, text in old.items():
        (tmp_path / name).write_text(text)
    for args in (["init", "-q"], ["add", "."], ["-c", "user.name=t", "-c", "user.email=t@example.org", "commit", "-qm", "first"]):
        subprocess.run(["git", *args], check=True)
    paths = ["."] if "other.py" in old else ["m.py"]
    assert main(["contracts", "--against", "HEAD", *paths]) == 0
    assert main(["contracts", *paths]) == 0
    for part in capsys.readouterr().out.split("# --- "):
        ast.parse(part.partition("\n")[2])
    for name, text in new.items():
        (tmp_path / name).write_text(text)
    assert main(["contracts", "--against", "HEAD", *paths]) == 1
    assert line in capsys.readouterr().out.split("\n")


def test_long_expressions(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "m.py"
    file.write_text(HEADER + f"def f() -> int:\n    return {' + '.join(['1'] * 700)}\n")
    assert main(["contracts", str(file)]) == 0 and capsys.readouterr().out.endswith("def f() -> int:\n    ...\n")
    assert main(["check", "--fast", str(file)]) == 0
