"""Programs of several modules."""
from __future__ import annotations

from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove, run_contracts
from sibon.tool.surface.link import load_imports, packed, unpacked

MONEY = """\
from typing import Annotated
from annotated_types import Ge
from sibon import SPEC, ensures, requires

type Cents = Annotated[int, Ge(0)]
LIMIT = 100


def add(a: Cents, b: Cents) -> Cents:
    if SPEC:
        ensures(lambda r: r == a + b)
    return a + b


def reduced(a: Cents) -> Cents:
    if SPEC:
        requires(a >= LIMIT)
        ensures(lambda r: r == a - LIMIT)
    return a - LIMIT
"""


@pytest.fixture
def project(tmp_path: Path) -> Path:
    (tmp_path / "pyproject.toml").touch()
    write(tmp_path, "shop/money.py", MONEY)
    return tmp_path


def write(root: Path, name: str, text: str) -> SourceFile:
    file = root / name
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_text(f"# sibon: 2027\n{text}", encoding="utf-8")
    return SourceFile(str(file), file.read_text(encoding="utf-8"))


def codes(src: SourceFile) -> list[str]:
    return [d.code for d in check(src)]


def verdicts(src: SourceFile) -> dict[str, str]:
    assert not check(src)
    return {r.function: r.verdict for r in prove(src) if not r.function.startswith("<")}


@pytest.mark.parametrize("line", [
    "from shop.money import Cents, add",
    "from .money import Cents, add",
])
def test_contracts_of_imported_functions(project: Path, line: str) -> None:
    src = write(project, "shop/cart.py", f"""{line}
from sibon import SPEC, ensures


def twice(a: Cents) -> Cents:
    if SPEC:
        ensures(lambda r: r == 2 * a)
    return add(a, a)
""")
    assert verdicts(src) == {"twice": "proved"}


def test_names_that_mean_something_else_in_another_module(project: Path) -> None:
    write(project, "shop/fee.py", """from shop.money import LIMIT, add as plus


def _more(n: int) -> int:
    return n + 1


def fee(add: int) -> int:
    return plus(LIMIT, max(_more(add), 0))
""")
    src = write(project, "shop/order.py", """from sibon import SPEC, ensures
from shop.fee import fee
from shop.money import reduced as add

LIMIT = 7


def _more(n: int) -> int:
    return n + 2


def order(reduced: int) -> int:
    if SPEC:
        ensures(lambda r: r == LIMIT + _more(reduced))
    if reduced == 1:
        return add(110)
    return LIMIT + _more(reduced)


def charge() -> int:
    return fee(1)
""")
    assert verdicts(src) == {"_more": "proved", "order": "proved", "charge": "proved"}
    assert not any(o.failures for o in run_contracts(src).values())


def test_a_counterexample_crosses_modules(project: Path) -> None:
    src = write(project, "shop/bad.py", """from shop.money import reduced


def bad(n: int) -> int:
    return reduced(max(n, 0))
""")
    report = next(r for r in prove(src) if r.function == "bad")
    assert report.verdict == "refuted"
    [goal] = [o for o in report.open if o.example is not None]
    assert (goal.goal.span.file, goal.goal.span.line) == (src.path, 6)


def test_a_mistake_in_an_imported_module_has_its_own_position(project: Path) -> None:
    other = write(project, "shop/other.py", "def f(n: int) -> int:\n    return 'a'\n")
    src = write(project, "shop/main.py", "from shop.other import f\n\n\ndef g() -> int:\n    return f(1)\n")
    [found] = check(src)
    assert (Path(found.span.file).resolve(), found.span.line) == (Path(other.path).resolve(), 3)


def test_records_and_exceptions(project: Path) -> None:
    write(project, "shop/item.py", """from dataclasses import dataclass


class Missing(Exception):
    pass


@dataclass(frozen=True, slots=True)
class Item:
    name: str
    price: int = 5


def price(items: tuple[Item, ...], name: str) -> int:
    if SPEC:
        raises(Missing)
    for item in items:
        if item.name == name:
            return item.price
    raise Missing
""".replace("from dataclasses", "from sibon import SPEC, raises\nfrom dataclasses", 1))
    src = write(project, "shop/main.py", """from shop.item import Item, Missing, price
from sibon import SPEC, ensures


def lookup(items: tuple[Item, ...], name: str) -> int:
    try:
        return price(items, name)
    except Missing:
        return 0


def free() -> Item:
    if SPEC:
        ensures(lambda r: r.price == 0)
    return Item("free", 0)
""")
    assert verdicts(src) == {"lookup": "proved", "free": "proved"}


@pytest.mark.parametrize(("line", "code"), [
    ("from shop.nothing import f", "S102"),
    ("from shop.money import subtract", "S104"),
    ("from shop.money import _hidden", "S104"),
    ("from shop.plain import f", "S102"),
    ("from . import money", "S103"),
    ("from shop.main import g", "S102"),
    ("from shop.back import h", "S102"),
])
def test_imports_that_cannot_be_followed(project: Path, line: str, code: str) -> None:
    (project / "shop/plain.py").write_text("def f(): ...\n", encoding="utf-8")
    write(project, "shop/back.py", "from shop.main import g\n\n\ndef h() -> int:\n    return 1\n")
    src = write(project, "shop/main.py", f"{line}\n\n\ndef g() -> int:\n    return 1\n")
    assert codes(src) == [code]


def test_the_search_stops_at_the_project(tmp_path: Path) -> None:
    write(tmp_path, "outside.py", "X = 1\n")
    (tmp_path / "inner").mkdir()
    (tmp_path / "inner/pyproject.toml").touch()
    assert codes(write(tmp_path, "inner/main.py", "from outside import X\n")) == ["S102"]


def test_two_files_for_one_name(project: Path) -> None:
    write(project, "shop/shop/money.py", MONEY)
    assert codes(write(project, "shop/main.py", "from shop.money import add\n")) == ["S102"]


def test_future_import_in_the_importing_module(project: Path) -> None:
    src = write(project, "shop/cart.py", """from __future__ import annotations
from shop.money import Cents, add


def twice(a: Cents) -> Cents:
    return add(a, a)
""")
    assert verdicts(src) == {"twice": "proved"}
    result = run_contracts(src)["twice"]
    assert result.runs and not result.failures


def test_a_program_survives_the_way_to_another_process(project: Path) -> None:
    src = load_imports(write(project, "shop/cart.py", "from shop.money import add\n"))[0]
    assert unpacked(packed(src)) == src


def test_the_command_line_reports_every_mistake_once(project: Path, capsys: pytest.CaptureFixture[str]) -> None:
    write(project, "shop/bad.py", "def f(n: int) -> int:\n    return 'a'\n")
    write(project, "shop/one.py", "from shop.bad import f\n")
    write(project, "shop/two.py", "from shop.bad import f\n")
    assert main(["check", str(project)]) == 1
    assert capsys.readouterr().out.count("shop/bad.py:3") == 1


def test_a_generic_function_of_another_module(project: Path) -> None:
    write(project, "shop/lists.py", """from sibon import SPEC, ensures


def last[T](xs: list[T], other: T) -> T:
    if SPEC:
        ensures(lambda r: r == (xs[-1] if len(xs) > 0 else other))
    return xs[-1] if len(xs) > 0 else other
""")
    src = write(project, "shop/use.py", """from sibon import SPEC, ensures
from shop.lists import last


def f() -> int:
    if SPEC:
        ensures(lambda r: r == 2)
    return last([1, 2], 0)


def g(names: list[str]) -> str:
    if SPEC:
        ensures(lambda r: len(names) > 0 or r == "none")
    return last(names, "none")
""")
    assert verdicts(src) == {"f": "proved", "g": "proved"}


def test_messages_use_the_names_of_the_program(project: Path) -> None:
    """Two modules define `Box`, so one of them has another name while it is checked."""
    write(project, "shop/lid.py", """from dataclasses import dataclass
from sibon import invariant


@dataclass(slots=True)
class Box:
    n: int

    @invariant
    def fits(self) -> bool:
        return self.n > 0


def make(n: int) -> Box:
    return Box(abs(n) + 1)
""")
    head = "from dataclasses import dataclass\nfrom shop.lid import make\n\n\n@dataclass(slots=True)\nclass Box:\n    text: str\n\n\n"
    src = write(project, "shop/box.py", head + "def f() -> int:\n    return make(1).size\n")
    assert [d.message for d in check(src)] == ["`lid.Box` has no operation `size`; it has fits, n"]
    src = write(project, "shop/box.py", head + "def f() -> None:\n    box = make(1)\n    box.n = 0\n")
    report, = prove(src, ["f"])
    assert [(o.goal.text, o.example.what if o.example else "") for o in report.open] == \
        [("lid.Box.fits", "makes box = lid.Box(n=0), for which lid.Box.fits is false")]
    (claim, example), = run_contracts(src)["f"].failures
    assert (claim.text, example.what) == ("lid.Box.fits", "makes box = lid.Box(n=0), for which lid.Box.fits is false")


def test_modules_that_give_the_same_name_to_different_imports(project: Path) -> None:
    write(project, "shop/least.py", """from typing import Annotated
from annotated_types import Ge as Bound
from sibon import SPEC, ensures

type Size = Annotated[int, Bound(3)]


def size(x: Size) -> int:
    if SPEC:
        ensures(lambda r: r >= 3)
    return x
""")
    src = write(project, "shop/most.py", """from typing import Annotated
from annotated_types import Le as Bound
from sibon import SPEC, ensures
from shop.least import Size, size


def f(x: Size, y: Annotated[int, Bound(3)]) -> bool:
    if SPEC:
        ensures(lambda r: r)
    return y <= size(x)
""")
    assert verdicts(src) == {"f": "proved"}


COUNT_DOWN = """\
def down(n: int) -> int:
    while n > 0:
        n -= 1
    return n
"""


def test_a_name_that_only_the_importing_module_defines(project: Path) -> None:
    write(project, "down.py", "from sibon import ensures\n" + COUNT_DOWN.replace("    while", "    if SPEC:\n        ensures(lambda r: r <= 0)\n    while"))
    found = check(write(project, "a.py", "from sibon import SPEC\nfrom down import down\ndef g() -> int:\n    return down(1)\n"))
    assert found[0].code == "S401" and "`SPEC` is not defined" in found[0].message and found[0].span.file.endswith("down.py")


def test_new_names_are_no_words_of_the_program(project: Path) -> None:
    write(project, "b.py", "def h() -> int:\n    return 1\n")
    src = write(project, "a.py", 'from b import h as other\ndef h(s: str) -> None:\n    assert s != "h_1"\n')
    [report] = [r for r in prove(src) if r.function == "h"]
    example = report.open[0].example
    assert report.open[0].goal.text == 'assert s != "h_1"' and example is not None and example.call == "h('h_1')"


def test_assumptions_of_an_imported_function(project: Path) -> None:
    write(project, "b.py", "from sibon import SPEC, assume\ndef f(n: int) -> int:\n    if SPEC:\n        assume(n != 0)\n    return 1 // n\n")
    [report] = [r for r in prove(write(project, "a.py", "from b import f\ndef g() -> int:\n    return f(0)\n")) if r.function == "g"]
    assert report.trusts == ("f",)


@pytest.mark.parametrize("options", [[], ["--fn", "down"]])
def test_a_constant_of_an_imported_module_that_cannot_be_evaluated(project: Path, options: list[str], capsys: pytest.CaptureFixture[str]) -> None:
    write(project, "b.py", "X = 1 // 0\n")
    src = write(project, "a.py", "from b import X\n" + COUNT_DOWN.replace("return n", "return X"))
    assert main(["check", "--level", "L3", "--no-cache", *options, src.path]) == 1
    assert capsys.readouterr().out.count("1 // 0") == 1
