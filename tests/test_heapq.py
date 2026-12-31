"""`heappush`, `heappop` and `heapify`."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from collections import defaultdict, deque
from heapq import heapify, heappop, heappush

from sibon import SPEC, Mut, decreases, done, ensures, implements, invariant, is_heap, mutating, old, raises, requires


"""


def codes(body: str) -> list[tuple[str, str]]:
    return [(d.code, d.message) for d in check(SourceFile("program.py", HEADER + body))]


def verdicts(body: str) -> dict[str, str]:
    src = SourceFile("program.py", HEADER + body)
    assert not check(src)
    return {r.function: r.verdict for r in prove(src) if r.function != "<module>"}


def function(body: str, ensured: str, required: str = "len(heap) > 0", result: str = "None") -> str:
    lines = "".join(f"    {line}\n" for line in body.splitlines())
    return (f"def f(heap: Mut[list[int]], xs: list[int], x: int) -> {result}:\n    if SPEC:\n        requires({required})\n"
            f"        ensures({ensured})\n{lines}")


@pytest.mark.parametrize(("body", "ensured"), [
    ("heappush(heap, x)", "is_heap(heap) and x in heap and len(heap) == len(old(heap)) + 1"),
    ("heappush(heap, x)", "heap.count(x) == old(heap).count(x) + 1 and sum(heap) == sum(old(heap)) + x"),
    ("heappush(heap, x)", "sorted(heap) == sorted(old(heap) + [x])"),
    ("heappop(heap)", "is_heap(heap) and all(old(heap)[0] <= y for y in heap)"),
    ("heappop(heap)", "sorted(heap) == sorted(old(heap))[1:]"),
    ("heappush(heap, x)\nheappop(heap)", "len(heap) == len(old(heap)) and (x in heap or x <= min(old(heap)))"),
    ("heap.append(x)\nheapify(heap)", "is_heap(heap) and heap[0] <= x and sorted(heap) == sorted(old(heap) + [x])"),
    ("heap.pop()", "is_heap(heap)"),
    ("heap.clear()\nheappush(heap, x)", "heap[0] == x and is_heap(heap)"),
    ("heap.sort()", "is_heap(heap)"),
])
def test_what_is_known(body: str, ensured: str) -> None:
    assert verdicts(function(body, ensured, "is_heap(heap) and len(heap) > 0")) == {"f": "proved"}


@pytest.mark.parametrize(("body", "ensured", "required"), [
    ("heappush(heap, x)", "heap[0] <= x", "len(heap) > 0"),                                     # it was no heap
    ("heappop(heap)", "all(old(heap)[0] <= y for y in heap)", "len(heap) > 0"),
    ("heap.append(x)", "is_heap(heap)", "is_heap(heap)"),
    ("heappush(heap, x)", "heap == old(heap) + [x]", "is_heap(heap)"),
    ("heap[0] = x", "is_heap(heap)", "is_heap(heap) and len(heap) > 0"),
    ("heappop(heap)", "is_heap(heap)", "is_heap(heap)"),                                        # it can be empty
    ("heapify(heap)", "heap == sorted(heap)", "len(heap) > 0"),
])
def test_what_is_wrong(body: str, ensured: str, required: str) -> None:
    assert verdicts(function(body, ensured, required)) == {"f": "refuted"}


def test_loops_keep_a_heap() -> None:
    assert verdicts("""\
def heap_sort(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == sorted(xs))
    heap = xs.copy()
    heapify(heap)
    out: list[int] = []
    while heap:
        if SPEC:
            invariant(out + sorted(heap) == sorted(xs))
            decreases(len(heap))
        out.append(heappop(heap))
    return out


def add(heap: Mut[list[int]], xs: list[int]) -> None:
    if SPEC:
        requires(is_heap(heap))
        ensures(is_heap(heap) and len(heap) == len(old(heap)) + len(xs))
    for x in xs:
        if SPEC:
            invariant(len(heap) == len(old(heap)) + len(done(xs)))
        heappush(heap, x)


def spoiled(heap: Mut[list[int]], xs: list[int]) -> None:
    if SPEC:
        requires(is_heap(heap))
        ensures(is_heap(heap))
    for x in xs:
        heappush(heap, x)
        heap.append(x)
""") == {"heap_sort": "proved", "add": "proved", "spoiled": "refuted"}


AGENDA = """\
class Agenda:
    def __init__(self) -> None:
        self.jobs: list[tuple[int, str]] = []

    @mutating
    def add(self, at: int, name: str) -> None:
        self.jobs = sorted(self.jobs + [(at, name)])

    @mutating
    def take(self) -> tuple[int, str]:
        if not self.jobs:
            raise LookupError
        return self.jobs.pop(0)

    @mutating
    def cancel(self, name: str) -> None:
        self.jobs = [job for job in self.jobs if job[1] != name]


@implements(Agenda)
class FastAgenda:
    def __init__(self) -> None:
        self.heap: list[tuple[int, str]] = []

    def _model(self) -> Agenda:
        agenda = Agenda()
        agenda.jobs = sorted(self.heap)
        return agenda

    @mutating
    def add(self, at: int, name: str) -> None:
        heappush(self.heap, (at, name))

    @mutating
    def take(self) -> tuple[int, str]:
        if not self.heap:
            raise LookupError
        return heappop(self.heap)

    @mutating
    def cancel(self, name: str) -> None:
        self.heap = [job for job in self.heap if job[1] != name]
        heapify(self.heap)
"""


def test_a_heap_behaves_like_a_sorted_list() -> None:
    assert {*verdicts(AGENDA).values()} == {"proved"}
    found = verdicts(AGENDA.replace("        heapify(self.heap)\n", ""))
    assert {name for name, verdict in found.items() if verdict != "proved"} == {"FastAgenda.take"}


def test_a_program_can_have_its_own_is_heap() -> None:
    src = SourceFile("program.py", """\
# sibon: 2027
from heapq import heappop, heappush as push

from sibon import SPEC, ensures, mutating, old, requires


def is_heap(n: int) -> int:
    return n


class Bag:
    def __init__(self) -> None:
        self.xs: list[int] = []

    @mutating
    def add(self, x: int) -> None:
        push(self.xs, is_heap(x))

    @mutating
    def least(self) -> int:
        if SPEC:
            requires(len(self.xs) > 0)
            ensures(lambda r: all(r <= x for x in old(self.xs)))
        return heappop(self.xs)
""")
    assert not check(src)
    assert {r.function: r.verdict for r in prove(src)}["Bag.least"] == "proved"


@pytest.mark.parametrize(("line", "code", "message"), [
    ("heappush(d, 1)", "S410", "`heappush` needs a list, not `deque[int]`"),
    ("heappush(xs, 'a')", "S410", "expected `int`, got `str`"),
    ("heappush([1], 2)", "S415", "`heappush` changes its first argument, which must be a variable, a field or an element of one"),
    ("heappop(xs, 1)", "S415", "`heappop` takes 1 positional argument, not 2"),
    ("heapify(rows)", "S412", "`list[int]` has no order; put `int`, `str` or fixed tuples of them into the list, such as `(priority, number)`"),
    ("n = len(xs) + heappop(xs)", "S416", "`heappop` changes its argument, but Python evaluates something else of this statement before it; "
                                          "give the call a statement of its own"),
    ("xs.heappush(1)", "S414", "`list[int]` has no operation `heappush`; it has count, index, append, extend, insert, pop, remove, __delitem__, clear, reverse, "
                               "sort, copy"),
])
def test_what_is_not_in_the_subset(line: str, code: str, message: str) -> None:
    assert (code, message) in codes(f"def f(xs: Mut[list[int]], d: Mut[deque[int]], rows: Mut[list[list[int]]]) -> None:\n    {line}\n")


def test_rows_of_a_dictionary() -> None:
    assert verdicts("""\
def f(rows: Mut[dict[str, list[int]]], more: Mut[defaultdict[str, list[int]]], k: str, x: int) -> None:
    if SPEC:
        ensures(k in rows and x in rows[k] and k in more and x in more[k])
    heappush(rows.setdefault(k, []), x)
    heappush(more[k], x)
""") == {"f": "proved"}
