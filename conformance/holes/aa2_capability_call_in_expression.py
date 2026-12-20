# adder: 2027
# id: AA2
# title: plain capability methods called in expression position
# source: docs/research/06_async_review.md AA2
# cause: effect-order
# stage: types
# expect: reject
# fix: DESIGN 4.4, a procedure call (Mut or capability parameter, capability method, async) only in statement position
# cpython: the call order over a frozenset differs between processes; under python -O checked makes no call
# model: the call sequence is an observable, so it must be fixed
from typing import Protocol

from adder import SPEC, Capability, ensures


class Audit(Capability, Protocol):
    def note(self, line: str) -> int:
        if SPEC:
            ensures(lambda r: r == len(line))
        raise NotImplementedError


def note_all(audit: Audit, names: frozenset[str]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(len(n) for n in names))
    return sum(audit.note(n) for n in names)


def checked(audit: Audit, line: str) -> int:
    assert audit.note(line) == len(line)
    return len(line)
