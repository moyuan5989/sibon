"""The hole corpus: programs on which an earlier rule set let CPython and the value model disagree.

Each file starts with the edition line and `# key: value` metadata. A closed hole names the rule that
rejects it. `expect: reject` marks a hole that no implemented rule rejects yet; those are strict expected
failures, so the metadata must be updated once a rule does. `expect: unproved` marks one that the verifier closes. U001 (not supported yet) closes nothing. Every `run:` expression is
executed on CPython and compared with the recorded result.
"""
from __future__ import annotations

import asyncio
import gc
import importlib.util
import inspect
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

from sibon.tool.rules import RULES
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.surface.subset import check_source

ROOT = Path(__file__).resolve().parents[2]
HOLES = ROOT / "conformance" / "holes"
ACCEPT = ROOT / "conformance" / "accept"

# Root causes.
CAUSES = {
    "non-name-reference", "representation", "abort-replaced", "builtin-table", "name-binding",
    "effect-order", "outside-model", "termination", "invariant", "flow-state",
}
# The stage that closes a hole.
STAGES = {"L0", "types", "borrow", "verify", "spec", "async"}

# Every known finding must have an entry.
KNOWN = (
    {f"H{i}" for i in range(1, 10)}
    | {f"A{i}" for i in range(1, 12)}
    | {f"SC{i}" for i in range(1, 6)}
    | {f"AH{i}" for i in range(1, 6)}
    | {f"R{i}" for i in range(1, 14)}
    | {f"V{i}" for i in range(1, 32)}
    | {"A1b", "A1c", "AA1", "AA2", "AA3", "AA4", "AA4b", "R6b", "R11b"}
)

HOLE_KEYS = ("id", "title", "cause", "stage", "expect", "fix", "cpython", "model")
ACCEPT_KEYS = ("id", "title", "run", "cpython", "model")

_META = re.compile(r"#\s*([a-z]+):\s*(.*)")


@dataclass(frozen=True, slots=True)
class Entry:
    path: Path
    meta: dict[str, str]

    def __str__(self) -> str:
        return self.meta.get("id", self.path.name)


def load(path: Path) -> Entry:
    meta: dict[str, str] = {}
    lines = path.read_text(encoding="utf-8").splitlines()
    for line in lines[1:]:
        if not line.startswith("#"):
            break
        m = _META.fullmatch(line)
        if m:
            meta[m.group(1)] = m.group(2).strip()
    return Entry(path, meta)


def entries(directory: Path) -> list[Entry]:
    return [load(p) for p in sorted(directory.glob("*.py"))]


HOLE_ENTRIES = entries(HOLES)
ACCEPT_ENTRIES = entries(ACCEPT)


def syntax_codes(entry: Entry) -> list[str]:
    text = entry.path.read_text(encoding="utf-8")
    return [d.code for d in check_source(SourceFile(str(entry.path), text))]


def all_codes(entry: Entry) -> list[str]:
    """The rules that reject the program, over all stages."""
    text = entry.path.read_text(encoding="utf-8")
    return [d.code for d in check(SourceFile(str(entry.path), text)) if d.code != "U001"]


# --- metadata -----------------------------------------------------------------------------------

def test_corpus_covers_every_known_finding() -> None:
    ids = [e.meta.get("id") for e in HOLE_ENTRIES]
    assert len(ids) == len(set(ids)), "duplicate ids"
    assert set(ids) == KNOWN


@pytest.mark.parametrize("entry", HOLE_ENTRIES, ids=str)
def test_hole_metadata(entry: Entry) -> None:
    missing = [k for k in HOLE_KEYS if k not in entry.meta]
    assert not missing, f"missing keys {missing}"
    assert entry.meta["cause"] in CAUSES
    assert entry.meta["stage"] in STAGES
    expect = entry.meta["expect"]
    if entry.meta["stage"] == "L0":
        assert expect in RULES, "a hole closed at L0 names the rule that closes it"
    else:
        assert expect in {"reject", "accept"} or (expect, entry.meta["stage"]) == ("unproved", "verify") or RULES[expect].stage == entry.meta["stage"]


@pytest.mark.parametrize("entry", ACCEPT_ENTRIES, ids=str)
def test_accept_metadata(entry: Entry) -> None:
    missing = [k for k in ACCEPT_KEYS if k not in entry.meta]
    assert not missing, f"missing keys {missing}"
    assert entry.meta["cpython"] == entry.meta["model"], "an accepted program agrees with the model"


# --- the checker --------------------------------------------------------------------------------

def _version(entry: Entry) -> list[pytest.MarkDecorator]:
    if str(entry) == "H6":
        return [pytest.mark.skipif(sys.version_info < (3, 15), reason="frozendict needs Python 3.15")]
    return []


def _hole_param(entry: Entry) -> Any:
    if entry.meta.get("expect") != "reject":
        return pytest.param(entry, id=str(entry))
    mark = pytest.mark.xfail(strict=True, reason=f"the {entry.meta.get('stage')} stage does not cover this yet")
    return pytest.param(entry, id=str(entry), marks=[*_version(entry), mark])


@pytest.mark.parametrize("entry", [_hole_param(e) for e in HOLE_ENTRIES])
def test_hole_is_closed(entry: Entry) -> None:
    found = all_codes(entry)
    expect = entry.meta["expect"]
    if expect == "accept":
        # The fix for these is semantic (a defined order, a runtime change); the program is legal.
        assert found == [], found
    elif expect == "unproved":
        assert found == []
        assert any(r.verdict in ("refuted", "unproved") for r in prove(SourceFile(entry.path.name, entry.path.read_text(encoding="utf-8"))))
    elif expect == "reject":
        assert found, "a later stage must reject this program"
    else:
        assert expect in found, found


@pytest.mark.parametrize(
    "entry", [e for e in HOLE_ENTRIES if e.meta.get("stage") != "L0"], ids=str
)
def test_open_hole_is_otherwise_well_formed(entry: Entry) -> None:
    """A hole left to a later stage must pass L0, so that stage rejects it for the right reason."""
    assert syntax_codes(entry) == []


@pytest.mark.parametrize("entry", ACCEPT_ENTRIES, ids=str)
def test_accepted_program_is_accepted(entry: Entry) -> None:
    assert syntax_codes(entry) == all_codes(entry) == []


# --- witnesses on CPython -------------------------------------------------------------------------

class FakeHttp:
    """A stateless capability that suspends once per call and records each request."""

    def __init__(self) -> None:
        self.requests: list[str] = []

    async def get(self, url: str) -> str:
        self.requests.append(url)
        await asyncio.sleep(0)
        return "body:" + url


def execute(entry: Entry) -> ModuleType:
    name = f"_sibon_witness_{entry.path.parent.name}_{entry.path.stem}"
    spec = importlib.util.spec_from_file_location(name, entry.path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses looks the module up while building the class
    try:
        spec.loader.exec_module(module)
    except BaseException:
        del sys.modules[name]
        raise
    return module


def evaluate(entry: Entry) -> tuple[str, str]:
    """Run the witness. Returns ("value", repr) or ("raises", exception class name)."""
    module = execute(entry)
    env: dict[str, Any] = dict(vars(module))
    env["http"] = FakeHttp()
    try:
        result = eval(entry.meta["run"], env)  # the corpus is ours; see the module docstring
        if inspect.iscoroutine(result):
            result = asyncio.run(result)
    except Exception as exc:
        return ("raises", type(exc).__name__)
    finally:
        sys.modules.pop(module.__name__, None)
    return ("value", repr(result))


def expected(text: str) -> tuple[str, str]:
    if text.startswith("raises "):
        return ("raises", text.removeprefix("raises ").split(",")[0].split()[0])
    return ("value", text)


WITNESSED = [e for e in HOLE_ENTRIES + ACCEPT_ENTRIES if "run" in e.meta]


@pytest.mark.parametrize("entry", [pytest.param(e, id=str(e), marks=_version(e)) for e in WITNESSED])
def test_witness_on_cpython(entry: Entry) -> None:
    gc.collect()                                    # some of them use up the stack, where finalizers of other tests would fail
    gc.disable()
    try:
        assert evaluate(entry) == expected(entry.meta["cpython"])
    finally:
        gc.enable()


def test_most_holes_have_a_runnable_witness() -> None:
    """Text-only witnesses are allowed only where the run needs a host we do not fake yet."""
    text_only = sorted(str(e) for e in HOLE_ENTRIES if "run" not in e.meta)
    assert text_only == ["AA2", "AA4b", "AH5"]
