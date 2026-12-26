# adder: 2027
"""Labels of issues: sets, frozen sets and an enumeration."""
from dataclasses import dataclass
from enum import Enum

from adder import SPEC, Mut, Own, clone, done, ensures, invariant, raises


class State(Enum):
    OPEN = "open"
    CLOSED = "closed"


@dataclass(frozen=True, slots=True)
class Issue:
    number: int
    labels: frozenset[str] = frozenset()
    state: State = State.OPEN


BLOCKING = frozenset({"a", "ab"})


def labels(issues: list[Issue]) -> list[str]:
    found: set[str] = set()
    for issue in issues:
        found |= {label for label in issue.labels if label != ""}
    return sorted(found)


def blocked(issues: tuple[Issue, ...]) -> set[int]:
    return {i.number for i in issues if i.state == State.OPEN and not BLOCKING.isdisjoint(i.labels)}


def retag(issue: Issue, old_labels: set[str], new_labels: set[str]) -> Issue:
    kept = issue.labels - frozenset(old_labels) | frozenset(new_labels)
    return Issue(issue.number, kept, State.CLOSED if len(kept) == 0 else issue.state)


def assign(free: Mut[set[int]], wanted: int) -> int:
    if SPEC:
        raises(KeyError, wanted not in free)
    free.remove(wanted)
    free.discard(wanted + 1)
    return len(free)


def groups(issues: list[Issue]) -> dict[State, set[int]]:
    out: dict[State, set[int]] = {State.OPEN: set(), State.CLOSED: set()}
    for issue in issues:
        out[issue.state].add(issue.number)
    return out


def merge(first: Own[set[int]], second: set[int]) -> set[int]:
    both = first & second
    first ^= second
    first.update(sorted(both))
    if min(first, default=0) < 0:
        first -= {x for x in first if x < 0}
    return first


def compare(a: set[int], b: set[int]) -> tuple[bool, bool, bool, bool]:
    return a <= b, a > b, a == b, a.issuperset(b)


def spread(xs: set[int]) -> int | None:
    copy = clone(xs)
    copy.add(0)
    return max(copy) - min(copy) if any(x != 0 for x in xs) else None


def first_repeated(xs: list[int]) -> int | None:
    seen: set[int] = set()
    for x in xs:
        if SPEC:
            invariant(seen == set(done(xs)))
        if x in seen:
            return x
        seen.add(x)
    return None


def pairs(xs: set[int]) -> frozenset[tuple[int, bool]]:
    if SPEC:
        ensures(lambda r: len(r) <= len(xs))
    return frozenset((x % 3, x > 0) for x in xs)
