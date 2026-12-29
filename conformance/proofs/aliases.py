# sibon: 2027
"""Generic type aliases. Every function is proved."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge

from sibon import SPEC, Mut, ensures, forall, implies, lemma, requires


@dataclass(frozen=True)
class Bad:
    reason: str


@dataclass(frozen=True)
class Good[T]:
    value: T


type Outcome[T] = Good[T] | Bad
type Table[K, V] = dict[K, list[V]]
type Swapped[A, B] = tuple[B, A]
type Twice[T] = Swapped[T, T]
type Count = Annotated[int, Ge(0)]
type Counted[T] = tuple[T, Count]
type Names = Table[str, int]


def first(xs: list[int]) -> Outcome[int]:
    if SPEC:
        ensures(lambda r: isinstance(r, Bad) if len(xs) == 0 else isinstance(r, Good) and r.value == xs[0])
    if len(xs) == 0:
        return Bad("empty")
    return Good(xs[0])


def value_or[T](outcome: Outcome[T], other: T) -> T:
    if SPEC:
        ensures(lambda r: r == (outcome.value if isinstance(outcome, Good) else other))
    match outcome:
        case Good(value):
            return value
        case Bad():
            return other


def add(table: Mut[Table[str, int]], key: str, value: int) -> None:
    if SPEC:
        requires(key not in table)
        ensures(table[key] == [value])
    table[key] = [value]


def count_of(names: Names, key: str) -> Count:
    return len(names[key]) if key in names else 0


def swap[A, B](pair: Swapped[A, B]) -> Swapped[B, A]:
    if SPEC:
        ensures(lambda r: r[0] == pair[1] and r[1] == pair[0])
    return pair[1], pair[0]


def total(pair: Twice[Count]) -> int:
    if SPEC:
        ensures(lambda r: r >= pair[0] >= 0)
    return pair[0] + pair[1]


def weight(item: Counted[str]) -> int:
    if SPEC:
        ensures(lambda r: r >= len(item[0]))
    return len(item[0]) + item[1]


@lemma
def outcomes() -> None:
    if SPEC:
        ensures(forall(Outcome[int], lambda o: implies(not isinstance(o, Bad), isinstance(o, Good))))
