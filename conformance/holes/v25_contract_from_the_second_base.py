# sibon: 2027
# id: V25
# title: a contract is lost if a class between has the method without one
# cause: name-binding
# stage: verify
# expect: unproved
# fix: a method has the contract of the nearest class above that has one
# run: run()
# cpython: 2
# model: 0
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, ensures


@dataclass(frozen=True, slots=True)
class A:
    n: int

    def one(self) -> int:
        if SPEC:
            ensures(lambda r: r == 1)
        return 1


@dataclass(frozen=True, slots=True)
class B(A):
    def one(self) -> int:
        return 1


@dataclass(frozen=True, slots=True)
class C(B):
    def one(self) -> int:
        return 2


def run() -> int:
    if SPEC:
        ensures(lambda r: r == 1)
    return C(0).one()
