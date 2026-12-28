"""Capabilities, async functions and `gather`: wrong programs are refuted by a run. The correct ones are in `conformance/proofs`."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = '''\
# sibon: 2027
from collections.abc import Callable
from dataclasses import dataclass
from typing import Annotated, Literal, Protocol

from annotated_types import Ge

from sibon import SPEC, Capability, Mut, decreases, ensures, mutating, old, raises, requires
from sibon.aio import gather, gather_all


class Down(Exception):
    pass


class Late(Exception):
    pass


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        if SPEC:
            requires(url.startswith("h"))
            raises(Down)
        raise NotImplementedError

    def now(self) -> int:
        if SPEC:
            ensures(lambda t: t >= 0)
        raise NotImplementedError

    @mutating
    def tick(self) -> int:
        raise NotImplementedError


async def size(http: Http, url: str) -> int:
    if SPEC:
        requires(url.startswith("h"))
        raises(Down)
        ensures(lambda n: n >= 0)
    body = await http.get(url)
    return len(body)


async def put(http: Http, url: str, log: Mut[list[int]]) -> None:
    if SPEC:
        requires(url.startswith("h"))
        raises(Down, then=log == old(log))
        ensures(len(log) == len(old(log)) + 1)
    n = await size(http, url)
    log.append(n)


async def plus(a: int, b: int) -> int:
    if SPEC:
        ensures(lambda r: r == a + b)
    return a + b


async def positive(x: int) -> int:
    if SPEC:
        raises(Late, x < 0)
        ensures(lambda r: r == x)
    if x < 0:
        raise Late
    return x


'''

WRONG = [
    ("postcondition", '''\
async def deterministic(http: Http) -> bool:
    if SPEC:
        raises(Down)
        ensures(lambda r: r)
    a = await size(http, "h")
    b = await size(http, "h")
    return a == b
'''),
    ("postcondition", '''\
def clock(http: Http) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    a = http.now()
    b = http.now()
    return b - a
'''),
    ("postcondition", '''\
def tick(http: Mut[Http]) -> bool:
    if SPEC:
        ensures(lambda r: r)
    a = http.tick()
    b = http.tick()
    return a == b
'''),
    ("no Down", '''\
async def undeclared(http: Http) -> int:
    return await size(http, "h")
'''),
    ("precondition", '''\
async def precondition(http: Http, url: str) -> int:
    if SPEC:
        raises(Down)
    return await size(http, url)
'''),
    ("raises", '''\
async def first_failure_stops(http: Http, a: Mut[list[int]], b: Mut[list[int]]) -> None:
    """After a failure of the first child, the second one still runs."""
    if SPEC:
        raises(Down, then=b == old(b))
        ensures(len(a) == len(old(a)) + 1)
    await gather(put(http, "h1", a), put(http, "h2", b))
'''),
    ("raises", '''\
async def failures(http: Http, a: Mut[list[int]], b: Mut[list[int]]) -> None:
    if SPEC:
        raises(Down, then=len(a) == len(old(a)) or len(b) == len(old(b)) + 1)
    await gather(put(http, "h1", a), put(http, "h2", b))
'''),
    ("precondition", '''\
async def child_precondition(http: Http, url: str) -> tuple[int, int]:
    if SPEC:
        raises(Down)
    return await gather(size(http, "h"), size(http, url))
'''),
    ("no Down", '''\
async def child_undeclared(http: Http) -> tuple[int, int]:
    return await gather(size(http, "h"), size(http, "h2"))
'''),
    ("precondition", '''\
async def all_precondition(http: Http, urls: list[str]) -> list[int]:
    if SPEC:
        raises(Down)
    return await gather_all(size(http, u) for u in urls)
'''),
    ("postcondition", '''\
async def all_length(http: Http, urls: list[str]) -> list[int]:
    if SPEC:
        raises(Down)
        ensures(lambda r: len(r) == len(urls))
    return await gather_all(size(http, u) for u in urls if u.startswith("h"))
'''),
    ("limit is at least 1", '''\
async def limit(http: Http, limit: int) -> list[int]:
    if SPEC:
        raises(Down)
    return await gather_all((size(http, u) for u in ("h", "ha")), limit=limit)
'''),
    ("postcondition", '''\
async def added(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(r[i] == xs[i] for i in range(len(xs))))
    return await gather_all(plus(x, i) for i, x in enumerate(xs))
'''),
    ("raises", '''\
async def positives(xs: list[int]) -> list[int]:
    if SPEC:
        raises(Late, len(xs) > 0 and xs[0] < 0)
    return await gather_all(positive(x) for x in xs)
'''),
    ("termination", '''\
async def forever(http: Http) -> int:
    try:
        return await size(http, "h")
    except Down:
        return await forever(http)
'''),
    ("disjoint", '''\
async def rows(http: Http, rows: Mut[list[list[int]]], i: int, j: int) -> None:
    if SPEC:
        requires(0 <= i < len(rows) and 0 <= j < len(rows))
        raises(Down)
    await gather(put(http, "h", rows[i]), put(http, "h", rows[j]))
'''),
]


@pytest.mark.parametrize(("kind", "text"), WRONG, ids=[t.partition("(")[0].split()[-1] for _, t in WRONG])
def test_wrong_programs_are_refuted(kind: str, text: str) -> None:
    src = SourceFile("program.py", HEADER + text)
    assert [d.render() for d in check(src)] == []
    name = text.partition("(")[0].split()[-1]
    [report] = prove(src, {name})
    assert report.verdict == "refuted"
    assert kind in {o.goal.kind for o in report.open if o.example is not None}


def test_arguments_of_children_cannot_fail() -> None:
    """The coroutine of an earlier child would be left behind."""
    src = SourceFile("program.py", HEADER + '''\
async def first(http: Http, xs: list[int]) -> tuple[int, int]:
    if SPEC:
        raises(Down)
        raises(IndexError)
    return await gather(size(http, "h"), plus(xs[0], 1))
''')
    assert [o.goal.kind for o in prove(src, {"first"})[0].open] == ["no IndexError"]


def test_a_method_can_share_its_object_with_another_child() -> None:
    src = SourceFile("program.py", HEADER + '''\
async def ask(g: Callable[[int], int]) -> int:
    return g(9)


async def add(xs: Mut[list[int]]) -> None:
    xs.append(9)


async def both(rows: Mut[list[list[int]]], i: int) -> None:
    if SPEC:
        requires(0 <= i < len(rows))
    await gather(add(rows[0]), ask(rows[i].count))


async def apart(rows: Mut[list[list[int]]], i: int) -> None:
    if SPEC:
        requires(0 < i < len(rows))
    await gather(add(rows[0]), ask(rows[i].count))
''')
    both, apart = prove(src, {"both", "apart"})
    assert [o.goal.kind for o in both.open] == ["disjoint"]
    assert apart.verdict == "proved"


def test_an_element_of_a_fixed_tuple_has_two_kinds_of_index() -> None:
    src = SourceFile("program.py", HEADER + '''\
def ask(xs: Mut[list[int]], g: Callable[[int], int]) -> int:
    xs.append(9)
    return g(9)


def same(i: int) -> int:
    if SPEC:
        requires(0 <= i < 2)
    rows = ([1], [2])
    return ask(rows[0], rows[i].count)


def other(i: int) -> int:
    if SPEC:
        requires(i == 1 or i == -1)
    rows = ([1], [2])
    return ask(rows[0], rows[i].count)
''')
    same, other = prove(src, {"same", "other"})
    assert same.verdict == "refuted" and [o.goal.kind for o in same.open] == ["disjoint"]
    assert other.verdict == "proved"


def test_bounds_can_be_negated_constants() -> None:
    src = SourceFile("program.py", HEADER + '''\
LOW = 2


def least(x: Annotated[int, Ge(-LOW)]) -> int:
    if SPEC:
        ensures(lambda r: r >= -2)
    return x


def below() -> Annotated[int, Ge(-LOW)]:
    return -3
''')
    assert [r.verdict for r in prove(src, {"least", "below"})] == ["proved", "refuted"]


def test_a_capability_that_always_raises() -> None:
    src = SourceFile("program.py", HEADER + '''\
class Closed(Capability, Protocol):
    def get(self) -> int:
        if SPEC:
            raises(Down, True)
        raise NotImplementedError
''')
    assert prove(src, {"Closed.get"})[0].verdict == "trusted"


def test_fields_of_an_exception_are_refined() -> None:
    src = SourceFile("program.py", HEADER + '''\
@dataclass(eq=False)
class Bad(Exception):
    code: Literal[1, 2]


def fail(n: int) -> None:
    if SPEC:
        raises(Bad, True)
    raise Bad(n)
''')
    [report] = prove(src, {"fail"})
    assert report.verdict == "refuted" and [o.goal.kind for o in report.open] == ["refinement"]


def test_a_capability_that_cannot_exist() -> None:
    src = SourceFile("program.py", HEADER + '''\
class Broken(Capability, Protocol):
    def get(self) -> int:
        if SPEC:
            ensures(lambda r: r > 0 and r < 0)
        raise NotImplementedError
''')
    assert prove(src, {"Broken.get"})[0].verdict == "contradictory"
