"""The hole corpus (PLAN 9.3): every known hole and ambiguity as a program, with its witness.

Each file in conformance/holes/ starts with the edition line and a block of `# key: value`
comments. The tests check three things:

1. Holes closed at L0 are rejected with the expected code. Holes waiting for a later stage are
   clean at L0 today and marked as expected failures, strictly, so the day a stage starts
   rejecting one the test turns red and the metadata has to be updated.
2. Where a file gives `run:`, the program is executed on this CPython and the result must match
   `cpython:`. This keeps every witness honest: the divergence is real, not remembered.
3. Programs in conformance/accept/ pass L0, and on CPython give the result the model predicts.

The checker itself never imports checked code (PLAN 9.1); only this test harness does.
"""
from __future__ import annotations

import asyncio
import importlib.util
import inspect
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

from adder.tool.rules import RULES
from adder.tool.source import SourceFile
from adder.tool.surface.subset import check_source

ROOT = Path(__file__).resolve().parents[2]
HOLES = ROOT / "conformance" / "holes"
ACCEPT = ROOT / "conformance" / "accept"

# Root causes, from DESIGN 14.2. A finding that fits none of them is itself a finding to report.
CAUSES = {
    "non-name-reference", "representation", "abort-replaced", "builtin-table", "name-binding",
    "effect-order", "outside-model", "termination", "invariant",
}
# Where a hole is closed: L0 syntax (WP3), types (WP6), rule B on BIR (WP7), proof obligations
# (WP10), the semantic spec (WP1), or the async stage of M2.
STAGES = {"L0", "types", "borrow", "verify", "spec", "async"}

# Every finding of the two reviews and the self-check (DESIGN 14.2) must have an entry.
KNOWN = (
    {f"H{i}" for i in range(1, 10)}
    | {f"A{i}" for i in range(1, 12)}
    | {"SC1", "SC2", "SC3"}
    | {f"AH{i}" for i in range(1, 6)}
    | {"AA1", "AA2", "AA3", "AA4", "AA4b"}
)

HOLE_KEYS = ("id", "title", "source", "cause", "stage", "expect", "fix", "cpython", "model")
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


def diagnostics(entry: Entry) -> list[str]:
    text = entry.path.read_text(encoding="utf-8")
    return [d.code for d in check_source(SourceFile(str(entry.path), text))]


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
        assert expect in {"reject", "accept"}


@pytest.mark.parametrize("entry", ACCEPT_ENTRIES, ids=str)
def test_accept_metadata(entry: Entry) -> None:
    missing = [k for k in ACCEPT_KEYS if k not in entry.meta]
    assert not missing, f"missing keys {missing}"
    assert entry.meta["cpython"] == entry.meta["model"], "an accepted program agrees with the model"


# --- the checker --------------------------------------------------------------------------------

def _l0_param(entry: Entry) -> Any:
    stage = entry.meta.get("stage")
    if stage == "L0" or entry.meta.get("expect") == "accept":
        return pytest.param(entry, id=str(entry))
    mark = pytest.mark.xfail(strict=True, reason=f"closed by the {stage} stage, not implemented yet")
    return pytest.param(entry, id=str(entry), marks=mark)


@pytest.mark.parametrize("entry", [_l0_param(e) for e in HOLE_ENTRIES])
def test_hole_is_closed(entry: Entry) -> None:
    found = diagnostics(entry)
    expect = entry.meta["expect"]
    if expect == "accept":
        # The fix for these is semantic (a defined order, a runtime change); the program is legal.
        assert found == [], found
    elif expect == "reject":
        assert found, "a later stage must reject this program"
    else:
        assert expect in found, found


@pytest.mark.parametrize(
    "entry", [e for e in HOLE_ENTRIES if e.meta.get("stage") != "L0"], ids=str
)
def test_open_hole_is_otherwise_well_formed(entry: Entry) -> None:
    """A hole left to a later stage must pass L0, so that stage rejects it for the right reason."""
    assert diagnostics(entry) == []


@pytest.mark.parametrize("entry", ACCEPT_ENTRIES, ids=str)
def test_accepted_program_passes_l0(entry: Entry) -> None:
    assert diagnostics(entry) == []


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
    name = f"_adder_witness_{entry.path.parent.name}_{entry.path.stem}"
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


@pytest.mark.parametrize("entry", WITNESSED, ids=str)
def test_witness_on_cpython(entry: Entry) -> None:
    assert evaluate(entry) == expected(entry.meta["cpython"])


def test_most_holes_have_a_runnable_witness() -> None:
    """Text-only witnesses are allowed only where the run needs a host we do not fake yet."""
    text_only = sorted(str(e) for e in HOLE_ENTRIES if "run" not in e.meta)
    assert text_only == ["AA2", "AA4b", "AH5"]
