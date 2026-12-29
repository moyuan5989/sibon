"""Calls from ordinary Python: what `guarded` lets through, and what goes wrong without it."""
import asyncio
import enum
import importlib
import importlib.util
import subprocess
import sys
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

from sibon import clone
from sibon.guard import BrokenContract, guarded
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove, run_contracts

ROOT = Path(__file__).resolve().parents[2]
TEXT = """\
# sibon: 2027
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge

from sibon import SPEC, Mut, Own, clone, done, ensures, ghost, implies, invariant, mutating, requires


@dataclass(frozen=True, slots=True)
class Item:
    size: Annotated[int, Ge(1)]

    def half(self, by: int = 2) -> int:
        if SPEC:
            requires(by > 0)
        return self.size // by


@dataclass(slots=True)
class Meter:
    limit: int
    used: int

    @invariant
    def within(self) -> bool:
        return 0 <= self.used <= self.limit

    @mutating
    def use(self, n: int) -> None:
        if SPEC:
            requires(0 <= n <= self.limit - self.used)
        self.used += n


def move(a: Mut[Meter], b: Mut[Meter]) -> None:
    a.used, b.used = 0, 0


def among[T](x: T, xs: list[T]) -> bool:
    if SPEC:
        requires(len(xs) > 0)
    return x in xs


def per(total: int, items: tuple[Item, ...], *, spare: int = 0) -> int:
    if SPEC:
        requires(len(items) + spare > 0)
    return total // (len(items) + spare)


def first_row_grows(rows: list[list[int]]) -> int:
    if SPEC:
        requires(len(rows) == 2)
        ensures(lambda r: r == len(rows[1]))
    mine = clone(rows)
    mine[0].append(1)
    return len(mine[1])


def copy_into(xs: Mut[list[int]], ys: Sequence[int]) -> None:
    if SPEC:
        ensures(len(xs) == len(ys) + 1)
    xs.clear()
    for y in ys:
        if SPEC:
            invariant(len(xs) == len(done(ys)))
        xs.append(y)
    xs.append(0)


def grow_first(rows: Mut[list[list[int]]]) -> None:
    if SPEC:
        requires(len(rows) == 2)
        ensures(len(rows) == 2)
    rows[0].append(1)


def take(xs: Own[list[int]]) -> list[int]:
    xs.append(0)
    return xs


def count(table: dict[str, int]) -> int:
    return len(table)


@ghost
def starts_low(xs: tuple[int, ...]) -> bool:
    return implies(len(xs) > 0, xs[0] < 10)


def total(xs: tuple[int, ...]) -> int:
    if SPEC:
        requires(starts_low(xs))
    return sum(xs)


def first(xs: tuple[int, ...]) -> int:
    if SPEC:
        requires(xs[0] > 0)
    return 1
"""


@pytest.fixture(scope="module")
def module(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Any]:
    path = tmp_path_factory.mktemp("guard") / "guarded_example.py"
    path.write_text(TEXT)
    spec = importlib.util.spec_from_file_location(path.stem, path)
    assert spec is not None and spec.loader is not None
    loaded: ModuleType = importlib.util.module_from_spec(spec)
    sys.modules[path.stem] = loaded
    spec.loader.exec_module(loaded)
    yield loaded
    del sys.modules[path.stem]


def test_the_functions_are_proved() -> None:
    src = SourceFile("example.py", TEXT)
    assert check(src) == []
    assert {r.function for r in prove(src) if r.verdict != "proved"} == {"first"}       # `xs[0]` can fail


def test_allowed_calls_behave_as_before(module: Any) -> None:
    item = module.Item(3)
    assert guarded(module.per)(10, (item,)) == 10
    assert guarded(module.per)(10, items=(), spare=5) == 2
    assert guarded(module.Item.half)(item) == 1
    assert guarded(module.count)({"a": 1}) == 1
    assert guarded(module.among)((1, "a"), [(1, "a")])
    with pytest.raises(TypeError, match="missing a required argument"):
        guarded(module.per)(10)
    assert guarded(module.per).__name__ == "per"


NOT_ALLOWED: list[tuple[str, tuple[Any, ...], str]] = [
    ("among", (1, []), "requires len(xs) > 0"),
    ("among", ([1], [[1]]), "`x` does not have the type"),
    ("among", (1.0, [1.0]), "`x` does not have the type"),
    ("per", (1, ()), "requires len(items) + spare > 0"),
    ("per", (True, ()), "`total` does not have the type"),
    ("per", (1, []), "`items` does not have the type"),
    ("count", (defaultdict(int),), "`table` does not have the type"),
    ("count", ({"a": None},), "`table` does not have the type"),
    ("first", ((0,),), "requires xs[0] > 0"),
    ("first", ((),), "cannot be evaluated"),
]


@pytest.mark.parametrize(("name", "args", "message"), NOT_ALLOWED)
def test_arguments_that_are_not_allowed(module: Any, name: str, args: tuple[Any, ...], message: str) -> None:
    with pytest.raises(BrokenContract) as caught:
        guarded(getattr(module, name))(*args)
    assert message in str(caught.value) and str(caught.value).startswith(f"{name}(")


def test_a_precondition_that_uses_a_ghost_function(module: Any) -> None:
    total = guarded(module.total)
    assert total(()) == 0 and total((9, 20)) == 29
    with pytest.raises(BrokenContract, match="requires starts_low"):
        total((10,))


def test_a_record_with_a_field_that_breaks_its_refinement(module: Any) -> None:
    with pytest.raises(BrokenContract):
        guarded(module.per)(1, (module.Item(0),))


def test_sharing_matters_only_for_what_changes(module: Any) -> None:
    row: list[int] = []
    assert module.first_row_grows([row, row]) == 0              # `clone` separates the rows
    assert guarded(module.first_row_grows)([row, row]) == 0
    xs = [1, 2]
    with pytest.raises(BrokenContract, match="reachable in two ways"):
        guarded(module.copy_into)(xs, xs)
    with pytest.raises(BrokenContract, match="reachable in two ways"):
        guarded(module.grow_first)([row, row])
    assert xs == [1, 2] and row == []
    guarded(module.copy_into)(xs, (7,))
    assert xs == [7, 0]


def test_objects_with_invariants(module: Any) -> None:
    meter = module.Meter(5, 1)
    guarded(module.Meter.use)(meter, 4)
    assert meter.used == 5
    with pytest.raises(BrokenContract, match="requires"):
        guarded(module.Meter.use)(meter, 1)
    with pytest.raises(BrokenContract, match="reachable in two ways"):
        guarded(module.move)(meter, meter)
    meter.used = 6
    with pytest.raises(BrokenContract, match="within"):
        guarded(module.Meter.use)(meter, 0)


def test_what_a_function_takes_over_is_copied(module: Any) -> None:
    xs = [1]
    assert guarded(module.take)(xs) == [1, 0] and xs == [1]


def test_a_method_of_an_object_is_not_a_function(module: Any) -> None:
    with pytest.raises(TypeError, match=r"pass it the object: guarded\(Item\.half\)"):
        guarded(module.Item(4).half)


@pytest.mark.parametrize("function", [len, subprocess.run, lambda: 0])
def test_only_functions_of_sibon_modules(function: Any) -> None:
    with pytest.raises(TypeError, match="is not a function of a Sibon module"):
        guarded(function)


def test_the_solver_is_not_loaded() -> None:
    code = "import sys, sibon.guard; print('z3' in sys.modules)"
    assert subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=True).stdout == "False\n"


def test_the_example_program() -> None:
    def run(text: str) -> tuple[int, str, str]:
        found = subprocess.run([sys.executable, ROOT / "examples" / "interop" / "main.py"], input=text, capture_output=True, text=True)
        return found.returncode, found.stdout, found.stderr

    assert run('{"cents": 100, "shares": {"ada": 1, "bob": 2, "eve": 3}}') == (0, "ada: 16\nbob: 34\neve: 50\n", "")
    for bad in ("", "[]", '{"cents": -1, "shares": {"a": 1}}', '{"cents": 1, "shares": {}}', '{"cents": 1, "shares": {"a": true}}'):
        code, out, error = run(bad)
        assert code == 1 and out == "" and error.startswith("bad request: "), bad


# --- clone ------------------------------------------------------------------------------------------------------------

@dataclass(slots=True)
class Box:
    items: list[int]


def test_clone_shares_nothing() -> None:
    row = [1]
    value = ([row, row], {"a": row}, Box(row), {3})
    copied = clone(value)
    assert copied == value
    parts = [copied[0][0], copied[0][1], copied[1]["a"], copied[2].items]
    assert len({id(p) for p in [*parts, row]}) == 5
    assert copied[3] is not value[3]


def test_a_type_parameter_stands_for_one_type(module: Any) -> None:
    assert guarded(module.among)(1, [2, 1]) and not guarded(module.among)((1, True), [(1, False)])
    for x, xs in ((True, [1]), ((1, 2), [(True, 2)])):
        with pytest.raises(BrokenContract, match="both bool and int"):
            guarded(module.among)(x, xs)


def test_a_type_parameter_in_fields_and_in_self(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    (tmp_path / "boxes_t.py").write_text("""\
# sibon: 2027
from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Box[T]:
    x: T

    def holds(self, y: T) -> bool:
        return self.x == y


def same[T](a: T, b: T) -> bool:
    return a == b
""")
    monkeypatch.setattr(sys, "path", [str(tmp_path), *sys.path])
    boxes = importlib.import_module("boxes_t")
    same, holds = guarded(boxes.same), guarded(boxes.Box.holds)
    box: Any = boxes.Box
    assert same(box(1), box(1)) and holds(box(1), 1) and not holds(box((1, True)), (1, False))
    for function, args in ((same, (box(1), box(True))), (holds, (box(1), True)), (same, ((box(1),), (box(True),)))):
        with pytest.raises(BrokenContract, match="both bool and int"):
            function(*args)

    class Level(enum.IntEnum):
        LOW = 1

    with pytest.raises(BrokenContract, match="does not have the type"):
        same(Level.LOW, 1)


# --- capabilities -------------------------------------------------------------------------------------------------------

HOST = """\
# sibon: 2027
from dataclasses import dataclass
from typing import Protocol

from sibon import SPEC, Capability, Mut, ensures, mutating, raises, requires
from sibon.aio import gather


class Down(Exception):
    pass


class Meter(Capability, Protocol):
    async def read(self, name: str) -> int:
        if SPEC:
            requires(name != "")
            raises(Down)
            ensures(lambda n: n >= 0)
        raise NotImplementedError

    @mutating
    def step(self, by: int = 1) -> int:
        if SPEC:
            ensures(lambda n: n >= by)
        raise NotImplementedError


async def both(meter: Meter, a: str, b: str) -> int:
    if SPEC:
        requires(a != "" and b != "")
        raises(Down)
        ensures(lambda n: n >= 0)
    x, y = await gather(meter.read(a), meter.read(b))
    return x + y


def advance(meter: Mut[Meter]) -> int:
    return meter.step()


async def first(xs: list[int]) -> int:
    if SPEC:
        requires(len(xs) > 0)
    return xs[0]


async def fail() -> None:
    if SPEC:
        raises(ValueError, True)
    raise ValueError


async def beside(meter: Meter) -> int:
    if SPEC:
        raises(Down)
    try:
        await gather(fail(), meter.read("a"))
    except ValueError:
        return 0
    return 1


@dataclass(eq=False)
class Coded(Exception):
    code: int


class Button(Capability, Protocol):
    def step(self) -> int:
        if SPEC:
            raises(Coded)
        raise NotImplementedError


class Lookup(Capability, Protocol):
    def step(self) -> int:
        if SPEC:
            raises(LookupError)
        raise NotImplementedError


def lookup(source: Lookup) -> int:
    try:
        return source.step()
    except LookupError:
        return -1


class Hidden(Capability, Protocol):
    @mutating
    def _step(self) -> int:
        raise NotImplementedError


def code(button: Button) -> int:
    try:
        return button.step()
    except Coded as error:
        return error.code + 1


def once(hidden: Mut[Hidden]) -> int:
    return hidden._step()


def steps(one: Mut[Meter], two: Mut[Meter]) -> int:
    if SPEC:
        ensures(lambda n: n >= 2)
    a = one.step()
    b = two.step()
    return a + b
"""


class Device:
    def __init__(self, answer: Any) -> None:
        self.answer = answer

    def _next(self) -> Any:
        if isinstance(self.answer, Exception):
            raise self.answer
        return self.answer

    async def read(self, name: str) -> Any:
        return self._next()

    def step(self, by: int = 1) -> Any:
        return self._next()


@pytest.fixture(scope="module")
def host(tmp_path_factory: pytest.TempPathFactory) -> ModuleType:
    src = SourceFile("host.py", HOST)
    assert [d.render() for d in check(src)] == []
    assert {r.verdict for r in prove(src)} == {"proved", "trusted"}
    path = tmp_path_factory.mktemp("host") / "host.py"
    path.write_text(HOST)
    spec = importlib.util.spec_from_file_location("host_under_test", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_async_functions_are_checked_when_they_start(host: ModuleType) -> None:
    assert asyncio.run(guarded(host.both)(Device(2), "a", "b")) == 4
    with pytest.raises(BrokenContract, match="requires"):
        asyncio.run(guarded(host.both)(Device(2), "", "b"))
    with pytest.raises(BrokenContract):
        asyncio.run(guarded(host.both)(object(), "a", "b"))


def test_arguments_can_change_before_a_coroutine_starts(host: ModuleType) -> None:
    xs = [3]
    started = guarded(host.first)(xs)
    xs.clear()
    with pytest.raises(BrokenContract, match="requires"):
        asyncio.run(started)


def test_a_broken_answer_wins_over_exceptions_of_other_children(host: ModuleType) -> None:
    with pytest.raises(BrokenContract, match="returned -1"):
        asyncio.run(guarded(host.beside)(Device(-1)))


def test_lookup_errors_from_a_host(host: ModuleType) -> None:
    lookup = guarded(host.lookup)
    assert lookup(Device(KeyError())) == lookup(Device(IndexError())) == -1
    with pytest.raises(BrokenContract):
        lookup(Device(TypeError()))


def test_fields_of_a_host_exception_are_checked(host: ModuleType) -> None:
    assert guarded(host.code)(Device(host.Coded(3))) == 4
    with pytest.raises(BrokenContract, match="raised"):
        guarded(host.code)(Device(host.Coded("3")))


def test_a_host_can_be_a_dataclass(host: ModuleType) -> None:
    @dataclass
    class Fixed:
        def _step(self) -> int:
            return 1

    assert guarded(host.once)(Fixed()) == 1


def test_answers_of_a_host_are_checked(host: ModuleType) -> None:
    with pytest.raises(host.Down):
        asyncio.run(guarded(host.both)(Device(host.Down()), "a", "b"))
    for answer in (-1, True, "1", None, KeyError("a")):
        with pytest.raises(BrokenContract, match="its contract does not allow"):
            asyncio.run(guarded(host.both)(Device(answer), "a", "b"))
    assert guarded(host.steps)(Device(1), Device(3)) == 4
    with pytest.raises(BrokenContract, match="returned 0"):
        guarded(host.steps)(Device(1), Device(0))


def test_a_changing_capability_is_not_shared(host: ModuleType) -> None:
    device = Device(1)
    with pytest.raises(BrokenContract):
        guarded(host.steps)(device, device)


def test_the_defaults_are_the_ones_of_the_declaration(host: ModuleType) -> None:
    """A proof assumes that the host gets them, so an implementation with others gets them too."""
    seen: list[int] = []

    class Implementation:
        async def read(self, name: str) -> int:
            return 0

        def step(self, by: int = 7) -> int:
            seen.append(by)
            return by

    assert guarded(host.advance)(Implementation()) == 1 and seen == [1]


def test_an_invariant_with_specification_functions(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """One module defines them, another one has the class, and ordinary Python calls it."""
    (tmp_path / "limits_a.py").write_text("""\
# sibon: 2027
from sibon import ghost, implies


@ghost
def fits(n: int, parts: int) -> bool:
    return implies(parts > 0, n // parts >= 1)
""")
    (tmp_path / "boxes_a.py").write_text("""\
# sibon: 2027
from dataclasses import dataclass

from sibon import SPEC, implies, invariant, requires
from limits_a import fits


@dataclass(frozen=True, slots=True)
class Box:
    n: int
    parts: int

    @invariant
    def sound(self) -> bool:
        return fits(self.n, self.parts) and implies(self.n == 0, 10 // (self.n + 1) == 10)


def size(b: Box) -> int:
    if SPEC:
        limit = b.n + 1
        requires(limit < 100)
    return b.n
""")
    monkeypatch.setattr(sys, "path", [str(tmp_path), *sys.path])
    boxes = importlib.import_module("boxes_a")
    size = guarded(boxes.size)
    assert size(boxes.Box(0, 0)) == 0 and size(boxes.Box(6, 2)) == 6
    with pytest.raises(BrokenContract, match="breaks Box.sound"):
        size(boxes.Box(1, 2))
    with pytest.raises(BrokenContract, match="limit < 100"):
        size(boxes.Box(100, 2))


def test_postponed_annotations(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    path = tmp_path / "links.py"
    path.write_text("""\
# sibon: 2027
from __future__ import annotations
from dataclasses import dataclass
from typing import Annotated
from annotated_types import Ge


@dataclass(frozen=True, slots=True)
class Link[T]:
    value: T
    size: Annotated[int, Ge(1)]
    tail: Link[T] | None

    def holds(self, x: T) -> bool:
        return self.value == x


def head(link: Link[int]) -> Annotated[int, Ge(1)]:
    return link.size
""")
    src = SourceFile(str(path), path.read_text())
    assert check(src) == []
    result = run_contracts(src, ["head"])["head"]
    assert result.runs and not result.failures
    monkeypatch.setattr(sys, "path", [str(tmp_path), *sys.path])
    links = importlib.import_module("links")
    head = guarded(links.head)
    link: Any = links.Link
    first = link(1, 2, None)
    assert head(first) == 2 and guarded(link.holds)(first, 1)
    for tail in (link(2, 0, None), link(True, 1, None)):
        with pytest.raises(BrokenContract):
            head(link(1, 1, tail))


def test_generic_classes(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    (tmp_path / "pairs_a.py").write_text("""\
# sibon: 2027
from dataclasses import dataclass, field

from sibon import Mut, invariant


@dataclass(slots=True)
class Bag[T]:
    items: list[T] = field(default_factory=list[T])
    n: int = 0

    @invariant
    def counted(self) -> bool:
        return self.n == len(self.items) and Bag[T]() == Bag[T]()


def size(b: Bag[int]) -> int:
    return b.n


def put[U](b: Mut[Bag[U]], x: U) -> None:
    b.items.append(x)
""")
    monkeypatch.setattr(sys, "path", [str(tmp_path), *sys.path])
    pairs = importlib.import_module("pairs_a")
    size, put = guarded(pairs.size), guarded(pairs.put)
    assert size(pairs.Bag([1, 2], 2)) == 2 and size(pairs.Bag[int]()) == 0
    for wrong in (pairs.Bag(["a"], 1), pairs.Bag([True], 1), pairs.Bag([1], 2), [1]):
        with pytest.raises(BrokenContract):
            size(wrong)
    with pytest.raises(BrokenContract, match="both bool and int"):
        put(pairs.Bag([1], 1), True)


NESTED = '''\
# sibon: 2027
from dataclasses import dataclass

from sibon import SPEC, done, ghost, implies, invariant, requires


@ghost
def short(xs: tuple[int, ...]) -> bool:
    n = 0
    for x in xs:
        if SPEC:
            invariant(n == len(done(xs)))
        n += 1
    return n <= 3


@dataclass(frozen=True, slots=True)
class Row:
    xs: tuple[int, ...]

    @invariant
    def bounded(self) -> bool:
        return implies(len(self.xs) > 0, short(self.xs))


@dataclass(frozen=True, slots=True)
class Pair:
    left: Row
    right: Row

    @invariant
    def fits(self) -> bool:
        return self.left.bounded() and len(self.right.xs) <= len(self.left.xs)


def width(p: Pair) -> int:
    if SPEC:
        requires(p.fits() and short(p.left.xs))
    return len(p.left.xs)
'''


def test_invariants_can_use_other_invariants_and_have_proof_steps(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    (tmp_path / "nested_invariants.py").write_text(NESTED)
    monkeypatch.setattr(sys, "path", [str(tmp_path), *sys.path])
    nested: Any = importlib.import_module("nested_invariants")
    width = guarded(nested.width)
    assert width(nested.Pair(nested.Row((1, 2)), nested.Row(()))) == 2
    with pytest.raises(BrokenContract, match=r"Pair\.fits"):
        width(nested.Pair(nested.Row(()), nested.Row((1,))))
    with pytest.raises(BrokenContract, match=r"Row\.bounded"):
        width(nested.Pair(nested.Row((1, 2, 3, 4)), nested.Row(())))


PLAIN = """\
# sibon: 2027
from sibon import SPEC, Mut, ensures, invariant, requires


class Meter:
    def __init__(self, limit: int) -> None:
        if SPEC:
            requires(limit >= 0)
        self.limit = limit
        self.marks: list[int] = []

    @invariant
    def within(self) -> bool:
        return len(self.marks) <= self.limit


def join(a: Mut[Meter], b: Meter) -> int:
    if SPEC:
        requires(a.limit > 0)
    a.marks = []
    return b.limit
"""


def test_objects_of_a_class_with_init(tmp_path: Path) -> None:
    path = tmp_path / "plain_meters.py"
    path.write_text(PLAIN)
    spec = importlib.util.spec_from_file_location("plain_meters", path)
    assert spec is not None and spec.loader is not None
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules["plain_meters"] = module
    try:
        spec.loader.exec_module(module)
        join, a, b = guarded(module.join), module.Meter(1), module.Meter(2)
        assert join(a, b) == 2
        with pytest.raises(BrokenContract, match="reachable in two ways"):
            join(a, a)
        b.marks = a.marks
        with pytest.raises(BrokenContract, match="reachable in two ways"):
            join(a, b)
        b.marks = [1, 2, 3]
        with pytest.raises(BrokenContract, match="Meter.within"):
            join(a, b)
        b.marks = ["x"]
        with pytest.raises(BrokenContract, match="`b` does not have the type"):
            join(a, b)
        del b.marks
        with pytest.raises(BrokenContract, match="`b` "):
            join(a, b)
        with pytest.raises(TypeError, match="guard a function that makes the object"):
            guarded(module.Meter.__init__)
    finally:
        del sys.modules["plain_meters"]


INHERITED = """\
# sibon: 2027
from dataclasses import dataclass
from sibon import SPEC, ensures, invariant


@dataclass(frozen=True)
class Base:
    n: int

    @invariant
    def positive(self) -> bool:
        return self.n > 0


@dataclass(frozen=True)
class Sub(Base):
    m: int


def size(b: Base) -> int:
    if SPEC:
        ensures(lambda r: r > 0)
    return b.n


def size_sub(b: Sub) -> int:
    if SPEC:
        ensures(lambda r: r > 0)
    return b.n
"""


def test_a_subclass_is_allowed_and_has_the_invariants_of_its_base(tmp_path: Path) -> None:
    path = tmp_path / "inherited_example.py"
    path.write_text(INHERITED)
    spec = importlib.util.spec_from_file_location(path.stem, path)
    assert spec is not None and spec.loader is not None
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[path.stem] = module
    try:
        spec.loader.exec_module(module)
        assert guarded(module.size)(module.Sub(1, 2)) == guarded(module.size_sub)(module.Sub(1, 2)) == 1
        for function, wrong in ((module.size, module.Base(-1)), (module.size, module.Sub(-1, 2)), (module.size_sub, module.Sub(-1, 2))):
            with pytest.raises(BrokenContract, match="Base.positive"):
                guarded(function)(wrong)
        with pytest.raises(BrokenContract, match="does not have the type"):
            guarded(module.size_sub)(module.Base(1))
        other = type("Other", (module.Base,), {"__module__": "elsewhere"})
        with pytest.raises(BrokenContract, match="does not have the type"):
            guarded(module.size)(other(1))
    finally:
        del sys.modules[path.stem]


UNBOUNDED = """\
# sibon: 2027
from sibon import SPEC, ensures, exists, forall, implies, requires


def first(xs: list[int]) -> int:
    if SPEC:
        requires(exists(int, lambda n: n in xs))
        ensures(lambda r: forall(int, lambda n: implies(n == r, n in xs)))
    return xs[0]


def least(n: int) -> int:
    if SPEC:
        requires(forall(int, lambda k: implies(k > n, k > 0)))
    return n


class Span:
    def __init__(self, n: int) -> None:
        self.start: int = n
        self.end: int = n


def beside(n: int) -> int:
    if SPEC:
        requires(exists(Span, lambda s: s.start == n and s.end != n))
    return n
"""


def test_a_call_needs_conditions_that_a_run_can_decide(tmp_path: Path) -> None:
    path = tmp_path / "unbounded_example.py"
    path.write_text(UNBOUNDED)
    spec = importlib.util.spec_from_file_location(path.stem, path)
    assert spec is not None and spec.loader is not None
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[path.stem] = module
    try:
        spec.loader.exec_module(module)
        assert guarded(module.first)([3]) == 3 and guarded(module.beside)(1) == 1
        for function, value in ((module.first, []), (module.first, [123456]), (module.least, 0)):
            with pytest.raises(BrokenContract, match="which no run can decide"):
                guarded(function)(value)
        with pytest.raises(BrokenContract, match="requires forall.*k > 0\\)\\)$"):
            guarded(module.least)(-5)
    finally:
        del sys.modules[path.stem]


ALIASES = """\
# sibon: 2027
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge

from sibon import SPEC, requires


@dataclass(frozen=True)
class Some[T]:
    value: T


type Maybe[T] = Some[T] | None
type Swapped[A, B] = tuple[B, A]
type Twice[T] = Swapped[T, T]
type Count = Annotated[int, Ge(0)]


def sizes(first: Maybe[int], second: Swapped[int, str], third: Twice[Count]) -> int:
    if SPEC:
        requires(third[0] > 0)
    return second[1] + third[0]
"""


def test_the_arguments_of_a_generic_alias_are_checked(tmp_path: Path) -> None:
    path = tmp_path / "alias_example.py"
    path.write_text(ALIASES)
    spec = importlib.util.spec_from_file_location(path.stem, path)
    assert spec is not None and spec.loader is not None
    module: Any = importlib.util.module_from_spec(spec)
    sys.modules[path.stem] = module
    try:
        spec.loader.exec_module(module)
        sizes, some = guarded(module.sizes), module.Some
        assert sizes(some(1), ("a", 2), (3, 4)) == 5
        assert sizes(None, ("a", 2), (3, 4)) == 5
        for wrong in ((some("a"), ("a", 2), (3, 4)), (some(1), (2, "a"), (3, 4)), (some(1), ("a", 2), (3, "b")), (some(1), ("a", 2), (3, -4))):
            with pytest.raises(BrokenContract, match="does not have the type"):
                sizes(*wrong)
    finally:
        del sys.modules[path.stem]
