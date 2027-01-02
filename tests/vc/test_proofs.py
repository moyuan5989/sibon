"""What is proved, what is not, and what the command line says about it."""
import json
import random
import sys
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, invariants, prove
from sibon.tool.vc.verify import Report
from fuzz_proofs import false_claim

ROOT = Path(__file__).resolve().parents[2]
CORRECT = [*sorted((ROOT / "conformance" / "proofs").glob("*.py")), ROOT / "examples" / "search.py", ROOT / "examples" / "pricing.py",
           ROOT / "examples" / "orders.py"]
HEADER = """\
# sibon: 2027
from __future__ import annotations
from collections.abc import Callable
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge, MinLen

from sibon import SPEC, Mut, decreases, ensures, implies, invariant, mutating, old, raises, requires


"""


def reports(text: str) -> dict[str, Report]:
    src = SourceFile("program.py", text)
    found = check(src)
    assert not found, [d.render() for d in found]
    return {r.function: r for r in prove(src)}


def open_goals(report: Report) -> list[str]:
    return [f"{o.goal.kind}: {o.goal.text}" for o in report.open]


NEVER_RUN = {"pairs", "same_members_is_transitive"}             # no run can tell whether their `requires` holds


@pytest.mark.parametrize("path", CORRECT, ids=lambda p: p.stem)
def test_correct_programs_are_proved(path: Path) -> None:
    text = path.read_text()
    found = reports(text)
    assert {n: (r.verdict, r.reason, open_goals(r)) for n, r in found.items() if r.verdict not in ("proved", "trusted")} == {}
    for name in sorted(n for n, r in found.items() if n != "<module>" and r.verdict == "proved"):
        wrong, runs = false_claim(name, text, random.Random(name), found=invariants(SourceFile("program.py", text)))
        assert wrong is None and (runs == 0 if name in NEVER_RUN else runs > 10), (name, wrong, runs)


COMMON_SUBSEQUENCE = '''\
# sibon: 2027
from sibon import SPEC, decreases, ensures, ghost, invariant, lemma, requires


@ghost
def common(s: str, t: str) -> int:
    if SPEC:
        decreases(len(s) + len(t))
    if len(s) == 0 or len(t) == 0:
        return 0
    if s[len(s) - 1] == t[len(t) - 1]:
        return 1 + common(s[:len(s) - 1], t[:len(t) - 1])
    return max(common(s[:len(s) - 1], t), common(s, t[:len(t) - 1]))


@lemma
def one_step(s: str, t: str, a: int, b: int) -> None:
    if SPEC:
        requires(1 <= a <= len(s) and 1 <= b <= len(t))
        ensures(common(s[:a], t[:b]) == (1 + common(s[:a - 1], t[:b - 1]) if s[a - 1] == t[b - 1]
                                         else max(common(s[:a - 1], t[:b]), common(s[:a], t[:b - 1]))))


@lemma
def nothing_in_common(s: str, t: str) -> None:
    if SPEC:
        ensures(all(common(s[:0], t[:k]) == 0 for k in range(len(t) + 1)))


@lemma
def nothing_in_nothing(s: str, t: str) -> None:
    if SPEC:
        ensures(common(s, t[:0]) == 0)


def longest_common(s: str, t: str) -> int:
    if SPEC:
        ensures(lambda r: r == common(s, t))
    n = len(s)
    m = len(t)
    if SPEC:
        nothing_in_common(s, t)
    row: tuple[int, ...] = tuple(0 for _ in range(m + 1))
    for i in range(n):
        if SPEC:
            invariant(0 <= i <= n)
            invariant(len(row) == m + 1)
            invariant(all(row[j] == common(s[:i], t[:j]) for j in range(m + 1)))
            nothing_in_nothing(s[:i + 1], t)
        new = [0]
        for j in range(m):
            if SPEC:
                invariant(0 <= j <= m)
                invariant(len(new) == j + 1)
                invariant(all(new[k] == common(s[:i + 1], t[:k]) for k in range(j + 1)))
            if s[i] == t[j]:
                new.append(row[j] + 1)
            else:
                if SPEC:
                    one_step(s, t, i + 1, j + 1)
                new.append(max(row[j + 1], new[j]))
        row = tuple(new)
    return row[m]
'''


def test_lemmas_are_enough_when_unfolding_a_definition_is_too_much() -> None:
    """Every unfolding triples the calls. The file is not in the corpus, because running `common` takes as long."""
    assert {r.verdict for r in reports(COMMON_SUBSEQUENCE).values()} == {"proved"}


def test_induction_needs_a_smaller_case_in_which_the_lemma_holds() -> None:
    found = reports("""\
# sibon: 2027
from sibon import SPEC, decreases, ensures, lemma, requires


def depth(n: int) -> int:
    if SPEC:
        requires(n >= 0)
    return 0 if n == 0 else depth(n - 1) + 1


@lemma
def wrong_from_the_start(n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(depth(n) == n + 1)


@lemma
def below_every_measure(n: int) -> None:
    if SPEC:
        decreases(n)
        ensures(n >= -1000000)


@lemma
def the_measure_stays(n: int, m: int) -> None:
    if SPEC:
        decreases(m)
        ensures(n != 1234567)


@lemma
def outside_the_precondition(n: int) -> None:
    if SPEC:
        requires(n >= 1000)
        ensures(depth(n) != 1000)
""")
    assert [n for n, r in found.items() if n in ("depth", "<module>") or r.verdict == "proved"] == ["<module>", "depth"]


@pytest.mark.parametrize("claim", [
    "power(3, 12) == 531440", "total((1, 2, 3, 4)) == 11", "is_even(9)", "largest(Fork(Leaf(3), Leaf(8))) == 3", "total((1, 2)) != 3",
    "sorted((2, 1, 2)) == [1, 2]", "sorted((2, 3, 1)) == [2, 3, 1]", "sorted(['b', 'ab']) == ['b', 'ab']",
])
def test_a_wrong_example_is_refuted(claim: str) -> None:
    text = (ROOT / "conformance/proofs/examples.py").read_text()
    text += f"\n\n@lemma\ndef wrong() -> None:\n    if SPEC:\n        ensures({claim})\n"
    assert reports(text)["wrong"].verdict == "refuted"


def test_numbers_have_one_ascending_order() -> None:
    found = reports("""\
# sibon: 2027
from sibon import SPEC, ensures, lemma, requires


@lemma
def only_one_order(xs: list[int]) -> None:
    if SPEC:
        requires(all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1)))
        requires(sorted(xs) == sorted([9, 4, 6, 3, 8]))
        ensures(xs == [3, 4, 6, 8, 9])
""")
    assert found["only_one_order"].verdict == "proved"


def test_a_definition_without_an_end_is_not_unfolded_forever() -> None:
    found = reports("""\
# sibon: 2027
from sibon import SPEC, ensures, lemma


def down(n: int) -> int:
    return down(n - 1) + 1


@lemma
def wrong() -> None:
    if SPEC:
        ensures(down(3) == 4)
""")
    assert found["down"].verdict != "proved" and found["wrong"].verdict != "proved"


MEASURES = '''\
# sibon: 2027
from __future__ import annotations
from dataclasses import dataclass
from sibon import SPEC, decreases, ensures, invariant, lemma, requires


def after_finally(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r <= n)
    i = n
    while i > 0:
        if SPEC:
            decreases(i)
        try:
            i -= 1
            continue
        finally:
            i += 5
    return i


def resets(a: int, b: int) -> int:
    if SPEC:
        requires(a >= 0 and b >= 0)
        ensures(lambda r: r <= b)
    x, y = a, b
    while x > 0:
        if SPEC:
            invariant(y >= 0)
            decreases(x, y)
        x -= 1
        y = y + 10
    return y


def partial_measure(xs: list[int], k: int) -> int:
    if SPEC:
        ensures(lambda r: r == k)
    i = k
    while i < len(xs) and i >= 0:
        if SPEC:
            decreases(xs[i])
        i = xs[i]
    return i


@dataclass(frozen=True)
class Leaf:
    pass


@dataclass(frozen=True)
class Node[T]:
    value: T
    rest: Node[T] | Leaf


@lemma
def generic_false[T](t: Node[T] | Leaf, x: T) -> None:
    if SPEC:
        ensures(t == Leaf() or t == Node(x, Leaf()))


@lemma
def shadowed(n: int, xs: tuple[int, ...]) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(all(n < 7 or n == x for n in range(n) for x in xs))
'''


def test_a_measure_that_grows_or_is_reset_proves_nothing_false() -> None:
    found = reports(MEASURES)
    assert {n: r.verdict for n, r in found.items() if n != "<module>"} \
        == dict.fromkeys(("after_finally", "resets", "partial_measure", "generic_false", "shadowed"), "refuted")


PLANTED = {
    "lower_bound_off_by_one": ["postcondition: all(x >= target for x in xs[r:])"],
    "lower_bound_stuck": ["termination: the loop ends: `decreases(...)` gets smaller"],
    "average": ["no ZeroDivisionError: total // count"],
    "last_gap": ["no IndexError: xs[-1]", "no IndexError: xs[-2]"],
    "c_style_mod": ["postcondition: (r >= 0) == (a >= 0)"],
}


def test_planted_faults_are_rejected() -> None:
    found = reports("# sibon: 2027\n" + (ROOT / "conformance" / "buggy.py").read_text())
    assert {n: open_goals(r) for n, r in found.items() if r.verdict != "proved"} == PLANTED
    assert found["lower_bound_weak_invariant"].inferred
    assert all(o.example is not None for r in found.values() if r.verdict == "refuted" for o in r.open)


# No small input breaks the last program. No input breaks the others: what they lack is a measure, or a contract for `Callable`.
NOT_REFUTED = {"a recursive function without a measure", "a loop without a measure",
               "a lambda that fails for an argument that its receiver can choose", "a character that does not exist"}
BUCKET = """\
@dataclass(slots=True)
class Bucket:
    capacity: int
    tokens: int

    @invariant
    def valid(self) -> bool:
        return self.capacity >= 1 and 0 <= self.tokens <= self.capacity

    def percent(self) -> int:
        return self.tokens * 100 // self.capacity

    @mutating
    def take(self, n: int) -> None:
        if SPEC:
            requires(0 <= n <= self.tokens)
        self.tokens -= n

"""
# Each program, and the kinds of the goals that must stay open.
REJECTED = {
    "an exception that the contract of a called function declares": ("""\
def g(n: int) -> int:
    if SPEC:
        raises(ValueError, n < 0)
    if n < 0:
        raise ValueError
    return n


def f(n: int) -> int:
    return g(n)
""", {"no ValueError"}),
    "an exception outside the declared condition": ("""\
def f(n: int) -> int:
    if SPEC:
        raises(ValueError, n < 0)
    if n <= 0:
        raise ValueError
    return n
""", {"raises"}),
    "no exception where one is declared": ("""\
def f(n: int) -> int:
    if SPEC:
        raises(ValueError, n <= 0)
    if n < 0:
        raise ValueError
    return n
""", {"raises"}),
    "a recursive function without a measure": ("""\
def f(n: int) -> int:
    return 0 if n >= 9 else f(n + 1)
""", {"termination"}),
    "a recursive call for the same tree": ("""\
@dataclass(frozen=True, slots=True)
class Node:
    left: Node | None


def f(t: Node) -> int:
    return 0 if t.left is None else f(t)
""", {"termination"}),
    "a stack that grows": ("""\
def f(xs: list[int]) -> None:
    while len(xs) > 0:
        if SPEC:
            decreases(xs)
        xs = xs[1:] + [0]
""", {"termination"}),
    "a local variable that leaves its annotation": ("""\
def f(n: int) -> int:
    left: Annotated[int, Ge(0)] = 5
    left -= n
    return left
""", {"refinement"}),
    "a list that becomes shorter than its annotation": ("""\
def f(xs: tuple[int, ...]) -> int:
    ys: Annotated[list[int], MinLen(1)] = [1]
    ys.extend(xs)
    ys.pop()
    return len(ys)
""", {"refinement"}),
    "a step that can be zero": ("""\
def f(n: int, step: int) -> list[int]:
    return [i for i in range(0, n, step)]
""", {"no ValueError"}),
    "a shift by a negative number": ("""\
def f(a: int, n: int) -> int:
    return a << n
""", {"shift is not negative"}),
    "a separator that can be empty": ("""\
def f(s: str, by: str) -> list[str]:
    return s.split(by)
""", {"no ValueError"}),
    "text that need not be there": ("""\
def f(s: str) -> int:
    return s.index("a")
""", {"no ValueError"}),
    "a loop without a measure": ("""\
def f(n: int) -> int:
    going = True
    while going:
        n -= 1
        going = n > 0
    return n
""", {"termination"}),
    "a measure that can be negative": ("""\
def f(n: int) -> int:
    if SPEC:
        decreases(n)
    return 0 if n == 0 else f(n - 1)
""", {"termination"}),
    "a precondition of a callee": ("""\
def g(n: int) -> int:
    if SPEC:
        requires(n > 0)
    return 10 // n


def f(n: int) -> int:
    return g(n)
""", {"precondition"}),
    "a specification that is not defined": ("""\
def f(xs: tuple[int, ...]) -> int:
    if SPEC:
        requires(xs[0] > 0)
    return 1
""", {"no IndexError"}),
    "elements that can be the same": ("""\
def move(a: Mut[list[int]], b: Mut[list[int]]) -> None:
    a.append(1)
    b.append(2)


def f(rows: Mut[list[list[int]]], i: int, j: int) -> None:
    if SPEC:
        requires(0 <= i < len(rows) and 0 <= j < len(rows))
    move(rows[i], rows[j])
""", {"disjoint"}),
    "either of two exceptions whose conditions overlap": ("""\
def g(a: int, b: int) -> int:
    if SPEC:
        raises(ValueError, a == 0)
        raises(KeyError, b == 0)
    if b == 0:
        raise KeyError("b")
    if a == 0:
        raise ValueError
    return a


def f(a: int, b: int) -> int:
    try:
        return g(a, b)
    except ValueError:
        return 0
    except KeyError:
        assert a != 0
        return 1
""", {"assertion"}),
    "a loop variable of an outer loop changed by an inner one": ("""\
def f(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == n)
    total = 0
    for _ in range(n):
        for _ in range(2):
            total += 1
    return total
""", {"postcondition"}),
    "a missing key": ("""\
def f(d: dict[str, int], k: str) -> int:
    return d[k] if len(d) > 0 else 0
""", {"no KeyError"}),
    "the order of equal dictionaries": ("""\
def f(a: dict[int, int], b: dict[int, int]) -> bool:
    if SPEC:
        requires(a == b)
        ensures(lambda r: r)
    return list(a) == list(b)
""", {"postcondition"}),
    "a function that sees the order": ("""\
def first(d: dict[int, int]) -> int:
    if SPEC:
        requires(len(d) > 0)
    return list(d)[0]


def f(a: dict[int, int], b: dict[int, int]) -> None:
    if SPEC:
        requires(a == b and len(a) > 0 and len(b) > 0)
        ensures(first(a) == first(b))
""", {"postcondition"}),
    "a key that comes back at the end": ("""\
def f(d: Mut[dict[int, int]], k: int) -> None:
    if SPEC:
        requires(k in d)
        ensures(d == old(d))
        ensures(list(d) == list(old(d)))
    v = d.pop(k)
    d[k] = v
""", {"postcondition"}),
    "a transfer to the same account": ("""\
def f(d: Mut[dict[int, int]], a: int, b: int) -> None:
    if SPEC:
        requires(a in d and b in d)
        ensures(d[a] == old(d)[a] - 1)
    d[b] += 1
    d[a] -= 1
""", {"postcondition"}),
    "lists under keys that can be the same": ("""\
def move(a: Mut[list[int]], b: Mut[list[int]]) -> None:
    b.extend(a)
    a.clear()


def f(d: Mut[dict[int, list[int]]], i: int, j: int) -> None:
    if SPEC:
        requires(i in d and j in d)
    move(d[i], d[j])
""", {"disjoint"}),
    "two entries of one key": ("""\
def f(xs: tuple[int, ...]) -> dict[int, bool]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs))
    return {x: True for x in xs}
""", {"postcondition"}),
    "a list changed before the exception": ("""\
def f(xs: Mut[list[int]], n: int) -> int:
    if SPEC:
        raises(ZeroDivisionError, n == 0, then=lambda e: xs == old(xs))
    xs.append(n)
    return 1 // n
""", {"raises"}),
    "a key that fails for an element": ("""\
def f(xs: list[int]) -> list[int]:
    return sorted(xs, key=lambda x: 10 // x)
""", {"no ZeroDivisionError"}),
    "a lambda that fails for an argument that its receiver can choose": ("""\
def g(h: Callable[[int], int], x: int) -> int:
    return h(x)


def f(x: int) -> int:
    return g(lambda y: 10 // y, 1 + x * x)
""", {"no ZeroDivisionError"}),
    "the order of elements with equal keys": ("""\
def f(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(r[i] <= r[j] for i in range(len(xs)) for j in range(i, len(xs))))
    return sorted(xs, key=lambda x: x // 2)
""", {"postcondition"}),
    "a promise about any function": ("""\
def f(g: Callable[[int], int], x: int) -> int:
    if SPEC:
        ensures(lambda r: r >= x)
    return g(x)
""", {"postcondition"}),
    "an object that breaks its invariant": (BUCKET + """\


def f(n: int) -> Bucket:
    return Bucket(n, 0)
""", {"class invariant"}),
    "a function that breaks the invariant of an object": (BUCKET + """\


def f(b: Mut[Bucket]) -> None:
    b.tokens += 1
""", {"class invariant"}),
    "a broken invariant that a later statement repairs": (BUCKET + """\


def f(b: Mut[Bucket]) -> None:
    b.capacity = 0
    b.capacity = b.tokens + 1
""", {"class invariant"}),
    "a method call without its precondition": (BUCKET + """\


def f(b: Mut[Bucket]) -> None:
    b.take(1)
""", {"precondition"}),
    "a claim about a field that changed": (BUCKET + """\


def f(b: Mut[Bucket]) -> int:
    if SPEC:
        requires(b.tokens > 0)
        ensures(lambda r: r == b.tokens)
    before = b.tokens
    b.take(1)
    return before
""", {"postcondition"}),
    "a promise about every type": ("""\
def f[T](x: T, y: T) -> bool:
    if SPEC:
        ensures(lambda r: r)
    return x == y
""", {"postcondition"}),
    "a generic function without its precondition": ("""\
def first[T](xs: list[T]) -> T:
    if SPEC:
        requires(len(xs) > 0)
    return xs[0]


def f(xs: list[int]) -> int:
    return first(xs)
""", {"precondition"}),
    "a character that does not exist": ("""\
def f(n: int) -> str:
    return chr(n) if n >= 0 else ""
""", {"no ValueError"}),
}


@pytest.mark.parametrize("name", REJECTED)
def test_wrong_programs_are_rejected(name: str) -> None:
    program, kinds = REJECTED[name]
    report = reports(HEADER + program)["f"]
    assert report.verdict == ("unproved" if name in NOT_REFUTED else "refuted")
    assert {o.goal.kind for o in report.open} == kinds


def test_where_a_method_must_restore_the_invariant() -> None:
    """A method can break the invariants of `self`, but not while something else sees the object. `percent` has no contract, so its body counts."""
    found = reports(HEADER + BUCKET + """\
    @mutating
    def swap(self, capacity: int) -> None:
        self.capacity = 0
        self.capacity = abs(capacity) + 1
        self.tokens = 0

    @mutating
    def early(self, capacity: int) -> int:
        self.capacity = capacity
        n = self.percent()
        self.capacity = self.tokens + 1
        return n

    def spare(self) -> int:
        if SPEC:
            ensures(lambda r: r >= 0)
        return self.capacity - self.tokens

    @mutating
    def seen(self, capacity: int) -> int:
        self.capacity = capacity
        n = self.spare()
        self.capacity = self.tokens + 1
        return n

    @mutating
    def leaves(self, capacity: int) -> None:
        if SPEC:
            raises(ValueError, capacity < 1)
        self.capacity = capacity
        self.tokens = 0
        if capacity < 1:
            raise ValueError
""")
    assert found["Bucket.swap"].verdict == "proved"
    for name in ("Bucket.seen", "Bucket.leaves"):
        assert (found[name].verdict, open_goals(found[name])) == ("refuted", ["class invariant: Bucket.valid"])
    early = found["Bucket.early"]
    assert early.verdict == "refuted" and [o.goal.kind for o in early.open] == ["no ZeroDivisionError"]


TOTALS = """\
class Totals:
    def __init__(self) -> None:
        self.items: list[int] = []
        self.total = 0
        self.changes = 0

    @invariant
    def added(self) -> bool:
        return self.total == sum(self.items)

    @invariant
    def counted(self) -> bool:
        return self.changes >= 0

    def rest(self) -> int:
        if SPEC:
            ensures(lambda r: r == 0)
        return self.total - sum(self.items)

    @mutating
    def _halve(self) -> None:
        for i in range(len(self.items)):
            self.items[i] //= 2

"""


@pytest.mark.parametrize(("body", "left"), [
    ("""\
        for i in range(len(self.items)):
            self.items[i] //= 2
            self.changes += 1
        self.total = sum(self.items)
""", []),
    ("""\
        for i in range(len(self.items)):
            self.items[i] //= 2
            self.changes += 1
""", ["Totals.added"]),
    ("""\
        for i in range(len(self.items)):
            self.items[i] //= 2
            self.changes -= 1
        self.total = sum(self.items)
""", ["Totals.counted"]),
    ("""\
        for i in range(len(self.items)):
            self.items[i] //= 2
            if self.items[i] == limit:
                return
        self.total = sum(self.items)
""", ["Totals.added"]),
    ("""\
        for i in range(len(self.items)):
            self.items[i] //= 2
            if self.items[i] == limit:
                break
        self.total = sum(self.items)
""", []),
    ("""\
        for i in range(len(self.items)):
            self.items[i] //= 2
            if self.rest() != 0:
                return
        self.total = sum(self.items)
""", ["Totals.added"]),
    ("""\
        for _ in range(limit):
            for i in range(len(self.items)):
                self.items[i] //= 2
            self.changes += 1
        self.total = sum(self.items)
""", []),
    ("""\
        for _ in range(limit):
            for i in range(len(self.items)):
                self.items[i] //= 2
            self.total = sum(self.items)
""", []),
    ("""\
        while self.items and self.items[-1] > limit:
            if SPEC:
                decreases(len(self.items))
            self.items.pop()
        self.total = sum(self.items)
""", []),
    ("""\
        self.total = 0
        for i, x in enumerate(self.items):
            if SPEC:
                invariant(self.total == sum(self.items[:i]))
            self.total += x
            self.changes += 1
""", []),
    ("""\
        self._halve()
        self.total = sum(self.items)
""", []),
])
def test_a_loop_can_break_an_invariant(body: str, left: list[str]) -> None:
    """It has to hold at the end, and when something else sees the object."""
    report = reports(HEADER + TOTALS + f"    @mutating\n    def change(self, limit: int) -> None:\n{body}")["Totals.change"]
    assert [o.goal.text for o in report.open] == left
    assert report.verdict == ("refuted" if left else "proved")


def test_the_line_of_an_invariant_that_a_call_breaks() -> None:
    """It is that of the call, not that of the contract of the method."""
    text = HEADER + """\
@dataclass(slots=True)
class Part:
    hi: int

    @mutating
    def grow(self, k: int) -> None:
        if SPEC:
            ensures(self.hi == old(self.hi) + k)
        self.hi += k


@dataclass(slots=True)
class Whole:
    part: Part
    size: int

    @invariant
    def measured(self) -> bool:
        return self.size == self.part.hi


def f(w: Mut[Whole]) -> None:
    w.part.grow(1)
"""
    (found,) = reports(text)["f"].open
    assert text.splitlines()[found.goal.span.line - 1] == "    w.part.grow(1)"


def test_a_recursion_through_a_generic_function_needs_a_measure() -> None:
    found = reports(HEADER + """\
def g[T](x: T) -> int:
    if SPEC:
        ensures(lambda r: r == 7)
    return h(1)


def h(n: int) -> int:
    if SPEC:
        ensures(lambda r: r == 7)
    return g(n)
""")
    assert {n: r.verdict for n, r in found.items() if n in ("g", "h")} == {"g": "unproved", "h": "unproved"}
    assert set(found) == {"<module>", "g", "h"}, "an instance has no report of its own"


def test_a_branch_about_a_character_says_nothing_about_the_other_branch() -> None:
    report = reports(HEADER + """\
def f(n: int) -> str:
    c = chr(n) if 0 <= n < 100 else ""
    assert n >= 0
    return c
""")["f"]
    assert open_goals(report) == ["assertion: assert n >= 0"]


def test_a_failure_of_a_callee_is_not_blamed_on_a_goal(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    path = tmp_path / "callee.py"
    path.write_text(HEADER + """\
def g(n: int) -> int:
    return [n][n]


def f(n: int) -> int:
    while n > 10:
        n -= 1
    return g(n)
""")
    code, out = run(capsys, "--fn", "f", str(path))
    assert code == 1 and "unproved f/termination#1" in out
    assert "f relies on something that is not true" in out and "raises IndexError(" in out


COUNTERS = """\
def empty(a: int, b: int) -> int:
    n = 0
    for i in range(a, b):
        if SPEC:
            invariant(i <= b)
        n += 1
    return n


def last(xs: tuple[int, ...]) -> int:
    n = 0
    for i in range(len(xs)):
        if SPEC:
            invariant(i == 0 or i < len(xs))
        n += 1
    return n


def shifted(xs: tuple[int, ...]) -> int:
    n = 0
    for i, x in enumerate(xs, 1):
        if SPEC:
            invariant(n == i)
        n += x
    return n


def left_early(xs: tuple[int, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == len(xs))
    n = 0
    for i in range(len(xs)):
        if SPEC:
            invariant(n == i)
        if xs[i] == 5:
            break
        n += 1
    return n
"""


def test_the_solver_and_the_runs_agree_about_loop_counters() -> None:
    found = reports(HEADER + COUNTERS)
    assert {n: [(o.goal.kind, o.example.call) for o in r.open if o.example is not None] for n, r in found.items() if n in COUNTERS} == {
        "empty": [("invariant on entry", "empty(0, -1)")],
        "last": [("invariant preserved", "last((0,))")],
        "shifted": [("invariant on entry", "shifted(())")],
        "left_early": [("postcondition", "left_early((5,))")],
    }


def test_a_precondition_that_nothing_satisfies() -> None:
    report = reports(HEADER + "def f(n: int) -> int:\n    if SPEC:\n        requires(n > 0 and n < 0)\n    return 1 // 0\n")["f"]
    assert report.verdict == "contradictory"


@pytest.mark.parametrize("program", [
    "def f(a: list[dict[str, int]], b: list[dict[str, int]]) -> bool:\n    return a == b\n",
    "type Nat = Annotated[int, Ge(0)]\n\n\ndef f(g: Callable[[Nat], int], x: int) -> int:\n    return g(x)\n",
])
def test_what_has_no_model_yet_is_reported(program: str) -> None:
    report = reports(HEADER + program)["f"]
    assert report.verdict == "unsupported" and report.reason


def run(capsys: pytest.CaptureFixture[str], *args: str) -> tuple[int, str]:
    code = main(["check", *args])
    return code, capsys.readouterr().out


def test_command_line(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    good, bad = tmp_path / "good.py", tmp_path / "bad.py"
    good.write_text("# sibon: 2027\ndef f(n: int) -> int:\n    return n // 2\n\n\ndef g(n: int) -> int:\n    return f(n)\n")
    bad.write_text("# sibon: 2027\ndef f(n: int) -> int:\n    return 2 // n\n")
    assert run(capsys, str(good)) == (0, "")
    assert run(capsys, "--fn", "g", str(good)) == (0, f"{good}:6:1: g is proved if these functions are: f\n")
    assert run(capsys, "--fn", "h", str(good)) == (2, "")
    assert main(["check", str(good)]) == 0
    assert capsys.readouterr().err == "0 diagnostics in 1 file; functions: 2 only free of errors\n"
    message = "integer division or modulo by zero" if sys.version_info < (3, 14) else "division by zero"
    assert run(capsys, str(bad)) == (1, f"{bad}:3:12: refuted f/no-ZeroDivisionError#1: 2 // n\n"
                                         f"    f(0): raises ZeroDivisionError('{message}')\n")
    code, out = run(capsys, "--json", str(bad))
    verdict, goal, end = map(json.loads, out.splitlines())
    assert code == 1 and verdict["verdict"] == "refuted"
    assert goal["id"] == "bad.f/no-ZeroDivisionError#1" and goal["status"] == "refuted" and goal["counterexample"]["call"] == "f(0)"
    assert end == {"schema": "sibon.end/1", "status": "not proved", "files": [str(bad)], "skipped": [], "diagnostics": 0, "verdicts": {"refuted": 1},
                   "left": ["f"], "trusted": [], "assume": [], "bare": []}
    assert run(capsys, "--fast", str(bad)) == (0, "")


@pytest.mark.parametrize(("options", "text", "code", "status"), [
    ([], "def f() -> int:\n    return 1\n", 0, "proved"),
    ([], "def f() -> int:\n    return 1 + ''\n", 1, "rejected"),
    (["--fast"], "def f() -> int:\n    return 1 // 0\n", 0, "proofs not run"),
    (["--fn", "f"], "def f() -> int:\n    return g()\ndef g() -> int:\n    return 1 // 0\n", 0, "only some functions checked"),
    ([], "from sibon import trusted\n@trusted\ndef f() -> int:\n    return 1\n", 0, "proved under assumptions"),
])
def test_the_last_record(capsys: pytest.CaptureFixture[str], tmp_path: Path, options: list[str], text: str, code: int, status: str) -> None:
    file = tmp_path / "file.py"
    file.write_text("# sibon: 2027\n" + text)
    assert main(["check", "--json", *options, str(file)]) == code
    assert json.loads(capsys.readouterr().out.splitlines()[-1])["status"] == status


def test_a_function_relies_on_the_copy_of_one_subclass(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    file = tmp_path / "file.py"
    file.write_text("""\
# sibon: 2027
from dataclasses import dataclass
from sibon import SPEC, ensures
@dataclass(slots=True)
class A:
    n: int
    def one(self) -> int:
        return 1
    def two(self) -> int:
        if SPEC:
            ensures(lambda r: r == 1)
        return self.one()
class B(A):
    def one(self) -> int:
        return self.n
def f(b: B) -> int:
    return b.two()
""")
    code, out = run(capsys, str(file))
    assert code == 1 and "f is proved if these functions are: B.two" in out
    code, out = run(capsys, "--fn", "f", "--fn", "A.two", str(file))
    assert code == 0 and "f is proved if these functions are: B.one, B.two" in out


def test_a_method_is_not_a_definition_because_of_its_name() -> None:
    found = reports(HEADER + "@dataclass(frozen=True)\nclass Box:\n    n: int\n    def get(self) -> int:\n        return self.n\n"
                    "    def twice(self) -> int:\n        return 2 * self.n\n\n"
                    "def f(d: dict[str, int], b: Box) -> int:\n    if SPEC:\n        ensures(lambda r: r == d.get('a', 0) + b.twice())\n"
                    "    return d.get('a', 0) + 2 * b.n\n")
    assert {n for n, r in found.items() if r.bare} == {"Box.get"}


def test_modules_that_are_checked_together(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    base, user = tmp_path / "base.py", tmp_path / "user.py"
    good = "# sibon: 2027\nfrom sibon import SPEC, ensures\ndef f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r > n)\n    return n + 1\n"
    base.write_text(good)
    user.write_text("# sibon: 2027\nfrom base import f\ndef g(n: int) -> int:\n    return f(n)\n")
    assert run(capsys, str(user)) == (0, "")
    assert run(capsys, "--fn", "g", str(user)) == (0, f"{user}:3:1: g is proved if these functions are: f\n")
    assert run(capsys, str(tmp_path)) == (0, "")
    base.write_text(good.replace("n + 1", "n"))
    code, out = run(capsys, str(tmp_path))
    assert code == 1 and out.endswith(f"{user}:3:1: g is proved if these functions are: f\n")
    code, alone = run(capsys, str(user))
    assert code == 1 and sorted(alone.splitlines()) == sorted(out.splitlines())


def test_only_what_a_module_needs_from_its_imports(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    head = "# sibon: 2027\nfrom sibon import SPEC, ensures\n"
    (tmp_path / "far.py").write_text(head + "def h(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r > n)\n    return n\n")
    (tmp_path / "near.py").write_text("# sibon: 2027\nfrom far import h\ndef g(n: int) -> int:\n    return h(n)\n"
                                      "def other(n: int) -> int:\n    return 1 // n\n")
    user = tmp_path / "user.py"
    user.write_text("# sibon: 2027\nfrom near import g\ndef f(n: int) -> int:\n    return g(n)\n")
    code, out = run(capsys, str(user))
    assert code == 1 and "refuted h/postcondition#1" in out and "other" not in out
    user.write_text("# sibon: 2027\nfrom near import other\ndef f(n: int) -> int:\n    return n\n")
    assert run(capsys, str(user)) == (0, "")                                # nothing relies on `other`
    (tmp_path / "far.py").write_text("# sibon: 2027\nfrom typing import Annotated\nfrom annotated_types import Ge\n"
                                     "LIMIT: Annotated[int, Ge(0)] = -1\ndef h(n: int) -> int:\n    return n\n")
    code, out = run(capsys, str(user))
    assert code == 1 and "far.py:4:" in out                                 # but every constant has the type that it says


def test_files_that_are_not_checked(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    plain, good = tmp_path / "plain.py", tmp_path / "good.py"
    plain.write_text("def f(n): return n\n")
    good.write_text("# sibon: 2027\ndef f(n: int) -> int:\n    return n\n")
    for command in (["check"], ["check", "--json"], ["test", "--json"], ["fix"]):
        assert main([*command, str(plain)]) == 2                            # success would say that it is checked
        assert "plain.py: not a Sibon module" in capsys.readouterr().err
        assert main([*command, str(plain), str(good)]) == 0
        said = capsys.readouterr()
        assert "plain.py: not a Sibon module" in said.err
        assert command != ["check", "--json"] or json.loads(said.out.splitlines()[-1])["status"] == "only some files checked"


def test_directories(capsys: pytest.CaptureFixture[str], tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    (tmp_path / ".hidden" / "code" / ".venv").mkdir(parents=True)
    (tmp_path / "elsewhere").mkdir()
    for folder in (".hidden/code", ".hidden/code/.venv"):
        (tmp_path / folder / "bad.py").write_text("# sibon: 2027\ndef f(n: int) -> int:\n    return 2 // n\n")
    monkeypatch.chdir(tmp_path / "elsewhere")
    code, out = run(capsys, "../.hidden/code")
    assert code == 1 and out.count("refuted") == 1
    assert main(["check", "."]) == 2 and main(["test", "."]) == 2       # nothing to check is not success


def test_the_consequences_of_a_refuted_goal_are_not_reported() -> None:
    report = reports("""\
# sibon: 2027
from sibon import SPEC, decreases, ensures, invariant, requires


def f(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == n)
    i = 0
    while i < n:
        if SPEC:
            invariant(i == 0)
            decreases(n - i)
        i += 1
    return 0
""")["f"]
    assert [o.goal.kind for o in report.open] == ["invariant preserved"]
    assert report.verdict == "refuted" and report.fails is None


def test_a_measure_is_defined_after_a_round() -> None:
    report = reports(HEADER + """\
def f() -> int:
    x = 1
    while x == 1:
        if SPEC:
            decreases(x, 1 // x)
        x = 0
    return x
""")["f"]
    assert "no ZeroDivisionError: 1 // x" in open_goals(report)


def test_a_loop_in_a_place_that_is_never_left_normally() -> None:
    report = reports(HEADER + """\
def f(k: int) -> int:
    for _ in range(2):
        try:
            k += 1
        finally:
            while k < 3:
                k += 1
                if k > 3:
                    break
                continue
    return k
""")["f"]
    assert report.verdict == "proved"


def test_defaults_of_exception_classes_are_checked() -> None:
    report = reports(HEADER + "@dataclass(eq=False)\nclass Bad(Exception):\n    code: int = 1 // 0\n\n\ndef f() -> None:\n    pass\n")["<module>"]
    assert open_goals(report) == ["no ZeroDivisionError: 1 // 0"]


def test_the_result_can_have_the_name_of_a_parameter() -> None:
    (left,) = reports(HEADER + "def f(x: int) -> int:\n    if SPEC:\n        ensures(lambda x: x == 0)\n    return x\n")["f"].open
    assert left.status == "refuted"


def test_large_integers_do_not_stop_the_search() -> None:
    report = reports(HEADER + f"def f(x: int) -> int:\n    if x == 0x1{'0' * 3600}:\n        return 1\n    return 0\n")["f"]
    assert report.verdict == "unsupported" and "13000 bits" in report.reason
