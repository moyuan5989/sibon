"""`deque` from `collections`."""
import collections

import pytest

from sibon import clone
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """\
# sibon: 2027
from collections import defaultdict, deque
from collections.abc import Sequence

from sibon import SPEC, Mut, clone, decreases, ensures, invariant, mutating, old, raises, requires


"""


def diagnostics(body: str) -> list[tuple[str, str]]:
    return [(d.code, d.message) for d in check(SourceFile("program.py", HEADER + body))]


def reports(body: str) -> dict[str, tuple[str, str]]:
    src = SourceFile("program.py", HEADER + body)
    assert not check(src)
    return {r.function: (r.verdict, "".join(o.example.what for o in r.open if o.example is not None)) for r in prove(src) if r.function != "<module>"}


def test_a_queue() -> None:
    found = reports("""\
class Queue:
    def __init__(self, limit: int) -> None:
        if SPEC:
            requires(limit > 0)
        self.limit = limit
        self.jobs: deque[str] = deque()

    @invariant
    def bounded(self) -> bool:
        return len(self.jobs) <= self.limit

    @mutating
    def add(self, job: str) -> bool:
        if SPEC:
            ensures(lambda r: list(self.jobs) == list(old(self.jobs)) + ([job] if r else []))
        if len(self.jobs) == self.limit:
            return False
        self.jobs.append(job)
        return True

    @mutating
    def take(self) -> str:
        if SPEC:
            raises(LookupError, len(self.jobs) == 0)
            ensures(lambda r: [r] + list(self.jobs) == list(old(self.jobs)))
        if not self.jobs:
            raise LookupError
        return self.jobs.popleft()

    @mutating
    def put_back(self, job: str) -> None:
        if SPEC:
            requires(len(self.jobs) < self.limit)
            ensures(self.jobs[0] == job and list(self.jobs)[1:] == list(old(self.jobs)))
        self.jobs.appendleft(job)
""")
    assert {verdict for verdict, _ in found.values()} == {"proved"}


def test_loops() -> None:
    found = reports("""\
def total(xs: deque[int]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(xs))
    n = 0
    for x in xs:
        n += x
    return n


def drain(xs: Mut[deque[int]]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == list(old(xs)) and len(xs) == 0)
    out: list[int] = []
    while xs:
        if SPEC:
            invariant(out + list(xs) == list(old(xs)))
            decreases(len(xs))
        out.append(xs.popleft())
    return out


def grouped(events: list[tuple[str, int]]) -> dict[str, deque[int]]:
    found: defaultdict[str, deque[int]] = defaultdict(deque)
    for who, at in events:
        found[who].append(at)
    return dict(found)


def count(rows: Mut[dict[str, deque[int]]], k: str) -> None:
    if SPEC:
        ensures(k in rows and len(rows[k]) >= 1)
    rows.setdefault(k, deque()).append(1)


def copies(xs: deque[int]) -> tuple[deque[int], deque[int]]:
    if SPEC:
        ensures(lambda r: r[0] == r[1] and r[0] == xs)
    return clone(xs), xs.copy()
""")
    assert {verdict for verdict, _ in found.values()} == {"proved"}


def test_examples_have_a_deque() -> None:
    assert reports("def f(xs: Mut[deque[int]]) -> int:\n    return xs.popleft()\n")["f"] == ("refuted", "raises IndexError('pop from an empty deque')")
    wrong = "def f(xs: Mut[deque[int]], x: int) -> None:\n    if SPEC:\n        ensures(xs[0] == x)\n    xs.append(x)\n"
    assert reports(wrong)["f"] == ("refuted", "returns None and leaves xs = deque([0, 1])")


@pytest.mark.parametrize(("line", "code", "message"), [
    ("ys = d[1:]", "S419", "`deque[int]` cannot be sliced; take the slice of `list(d)`"),
    ("b = d == xs", "S411", "`deque[int]` and `list[int]` are different types and never comparable"),
    ("e: deque[int] = xs", "S410", "expected `deque[int]`, got `list[int]`; convert it with `deque(...)`"),
    ("e: deque[int] = []", "S410", "an empty `deque[int]` is `deque()`"),
    ("e: list[int] = d", "S410", "expected `list[int]`, got `deque[int]`; convert it with `list(...)`"),
    ("n = size(d)", "S410", "expected `Sequence[int]`, got `deque[int]`; a deque has no slices, so convert it with `tuple(...)`"),
    ("n = d.pop(0)", "S415", "`d.pop` takes 0 positional arguments, not 1"),
    ("e: deque[int] = deque(maxlen=3)", "S415", "`deque` has no keyword argument `maxlen` in the subset"),
    ("e = deque()", "C408", "the element type of `deque()` is not known here; annotate the variable, such as `xs: deque[int] = deque()`"),
    ("e = d + d", "S419", "`+` is not defined on `deque[int]` and `deque[int]`"),
])
def test_what_a_deque_cannot_do(line: str, code: str, message: str) -> None:
    body = f"def size(xs: Sequence[int]) -> int:\n    return len(xs)\n\n\ndef f(d: Mut[deque[int]], xs: list[int]) -> None:\n    {line}\n"
    assert diagnostics(body) == [(code, message)]


def test_a_list_or_a_deque() -> None:
    assert diagnostics("def f(x: list[int] | deque[int]) -> int:\n    return len(x)\n") == [
        ("S405", "a value is a list or a deque, not one of the two; use `deque[int]`")]


def test_clone_copies_what_is_inside() -> None:
    row = collections.deque([[1]])
    copy = clone(row)
    copy[0].append(2)
    assert type(copy) is collections.deque and row == collections.deque([[1]])
