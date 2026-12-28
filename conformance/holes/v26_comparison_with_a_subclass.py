# sibon: 2027
# id: V26
# title: Python asks the subclass on the right side first
# cause: name-binding
# stage: L0
# expect: D304
# fix: a class with a base has one of `__lt__` and `__gt__`
# run: run()
# cpython: False
# model: 0
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, ensures


@dataclass(frozen=True, slots=True)
class A:
    n: int

    def __lt__(self, other: A) -> bool:
        return True


@dataclass(frozen=True, slots=True)
class B(A):
    def __gt__(self, other: A) -> bool:
        return False


def run() -> bool:
    if SPEC:
        ensures(lambda r: r)
    return A(1) < B(1)
