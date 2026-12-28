"""Autofixes: each produces the expected text, still parses, and removes its own diagnostic."""
from __future__ import annotations

import textwrap

import pytest

from sibon.tool.cli import fix_text
from sibon.tool.rules import RULES
from sibon.tool.source import SourceFile
from sibon.tool.surface.subset import check_source


def module(body: str) -> str:
    return "# sibon: 2027\n" + textwrap.dedent(body).lstrip("\n")


FIXES: list[tuple[str, str, str]] = [
    ("S107",
     "from sibon import SPEC\ndef f(x: int) -> None:\n    print(x)\n",
     "from sibon import SPEC, trace\ndef f(x: int) -> None:\n    trace(x)\n"),
    ("S107",
     '"""Doc."""\ndef f(x: int) -> None:\n    print(x)\n',
     '"""Doc."""\nfrom sibon import trace\ndef f(x: int) -> None:\n    trace(x)\n'),
    ("S111",
     "def f(a: int, b: int) -> bool:\n    return a is not b\n",
     "def f(a: int, b: int) -> bool:\n    return a != b\n"),
    ("S113",
     "from collections.abc import Sequence\ndef f(xs: Sequence[int] = []) -> int:\n    return len(xs)\n",
     "from collections.abc import Sequence\ndef f(xs: Sequence[int] = ()) -> int:\n    return len(xs)\n"),
    ("S114",
     "def f(n: int) -> list[list[int]]:\n    return [[0] * n] * 3\n",
     "def f(n: int) -> list[list[int]]:\n    return [[0] * n for _ in range(3)]\n"),
    ("S127",
     "from enum import Enum\nclass Color(Enum):\n    RED = 1\nRED = Color.RED\n"
     "def f(c: Color) -> int:\n    match c:\n        case RED:\n            return 1\n",
     "from enum import Enum\nclass Color(Enum):\n    RED = 1\nRED = Color.RED\n"
     "def f(c: Color) -> int:\n    match c:\n        case Color.RED:\n            return 1\n"),
    ("S129",
     "from dataclasses import dataclass\n@dataclass(frozen=True)\nclass P:\n    x: int\n",
     "from dataclasses import dataclass\n@dataclass(frozen=True, slots=True)\nclass P:\n    x: int\n"),
    ("S129",
     "from dataclasses import dataclass\n@dataclass\nclass P:\n    x: int\n",
     "from dataclasses import dataclass\n@dataclass(slots=True)\nclass P:\n    x: int\n"),
    ("S130",
     "async def a() -> int:\n    return 1\nasync def f() -> int:\n    x = await a() + await a()\n    return x\n",
     "async def a() -> int:\n    return 1\nasync def f() -> int:\n    awaited_1 = await a()\n"
     "    awaited_2 = await a()\n    x = awaited_1 + awaited_2\n    return x\n"),
    ("S132",
     "import asyncio\nfrom sibon.aio import gather_all\nasync def a() -> int:\n    return 1\n"
     "async def f() -> None:\n    await asyncio.gather(a(), a())\n",
     "import asyncio\nfrom sibon.aio import gather_all, gather\nasync def a() -> int:\n    return 1\n"
     "async def f() -> None:\n    await gather(a(), a())\n"),
    ("S139",
     "from sibon import Mut\ndef f(xs: Mut[list[int]]) -> None:\n    xs = []\n",
     "from sibon import Mut\ndef f(xs: Mut[list[int]]) -> None:\n    xs.clear()\n"),
    ("C201",
     "def f(x: int | None) -> bool:\n    return x != None\n",
     "def f(x: int | None) -> bool:\n    return x is not None\n"),
    ("C202",
     "def f(a: list[int], b: list[int]) -> list[int]:\n    return [x + y for x, y in zip(a, b)]\n",
     "def f(a: list[int], b: list[int]) -> list[int]:\n    return [x + y for x, y in zip(a, b, strict=True)]\n"),
    ("C202",
     "def f(a: list[int], b: list[int]) -> list[int]:\n    return [x + y for x, y in zip(a, b, strict=False)]\n",
     "def f(a: list[int], b: list[int]) -> list[int]:\n    return [x + y for x, y in zip(a, b, strict=True)]\n"),
    ("C202",
     "def f(a: list[int], b: list[int]) -> list[int]:\n    return [x + y for x, y in zip(\n        a,\n        b,\n    )]\n",
     "def f(a: list[int], b: list[int]) -> list[int]:\n    return [x + y for x, y in zip(\n        a,\n        b, strict=True\n    )]\n"),
]


@pytest.mark.parametrize(("code", "before", "after"), FIXES, ids=[f"{c}-{i}" for i, (c, _, _) in enumerate(FIXES)])
def test_fix(code: str, before: str, after: str) -> None:
    src = SourceFile("t.py", module(before))
    assert any(d.code == code and d.fix is not None for d in check_source(src)), "no fix offered"
    fixed, _ = fix_text(src)
    assert fixed == module(after)
    assert code not in [d.code for d in check_source(SourceFile("t.py", fixed))]


def test_every_autofix_rule_has_a_test() -> None:
    tested = {c for c, _, _ in FIXES}
    assert sorted(c for c, r in RULES.items() if r.autofix and r.stage == "syntax" and c not in tested) == []


def test_unsafe_await_split_is_not_offered() -> None:
    body = ("async def a() -> int:\n    return 1\n"
            "async def f(d: dict[str, int]) -> int:\n    x = d['k'] + await a()\n    return x\n")
    (diag,) = [d for d in check_source(SourceFile("t.py", module(body))) if d.code == "S130"]
    assert diag.fix is None          # d['k'] may raise before the await; hoisting would reorder it


def test_skill_file_rule_table_is_current() -> None:
    from pathlib import Path

    from sibon.tool.rules import rules_markdown

    text = (Path(__file__).resolve().parents[2] / "skills" / "sibon.md").read_text(encoding="utf-8")
    table = text.split("<!-- rules:begin -->\n", 1)[1].split("<!-- rules:end -->", 1)[0]
    assert table.strip() == rules_markdown().strip(), "run: sibon rules --markdown, and paste into skills/sibon.md"


def test_skill_file_names_every_operation() -> None:
    from pathlib import Path

    from sibon.tool.types import table
    from sibon.tool.types.ty import INT, STR, DictOf, ListOf, SetOf

    text = (Path(__file__).resolve().parents[2] / "skills" / "sibon.md").read_text(encoding="utf-8")
    section = text.split("## Operations\n", 1)[1].split("\n## ", 1)[0]
    operations = {*table.FUNCTIONS, *(m for ty in (STR, ListOf(INT), DictOf(STR, INT), SetOf(INT)) for m in table.methods(ty))}
    assert {o for o in operations if o not in section.replace("`", " ").split() and f"{o}`" not in section} - {"assert_never"} == set()
