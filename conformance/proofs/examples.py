# sibon: 2027
"""Examples: calls with literal arguments, computed by the definitions. Every function is proved."""
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, ensures, lemma, requires


def power(b: int, n: int) -> int:
    if SPEC:
        requires(n >= 0)
    return 1 if n == 0 else b * power(b, n - 1)


def total(xs: tuple[int, ...]) -> int:
    return 0 if len(xs) == 0 else xs[0] + total(xs[1:])


def is_even(n: int) -> bool:
    if SPEC:
        requires(n >= 0)
    return n == 0 or not is_even(n - 1)


@dataclass(frozen=True, slots=True)
class Leaf:
    value: int


@dataclass(frozen=True, slots=True)
class Fork:
    left: Tree
    right: Tree


type Tree = Leaf | Fork


def largest(tree: Tree) -> int:
    match tree:
        case Leaf(value):
            return value
        case Fork(left, right):
            return max(largest(left), largest(right))


@lemma
def examples() -> None:
    if SPEC:
        ensures(power(3, 12) == 531441)
        ensures(total((1, 2, 3, 4, 5)) == 15)
        ensures(is_even(14) and not is_even(9))
        ensures(largest(Fork(Fork(Leaf(3), Leaf(8)), Leaf(5))) == 8)
        ensures(sorted((9, 4, 6, 4)) == [4, 4, 6, 9])
        ensures(sorted(["b", "ab", "", "B"]) == ["", "B", "ab", "b"])


@lemma
def in_order(xs: tuple[int, ...]) -> None:
    if SPEC:
        requires(all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs))))
        ensures(sorted(xs) == list(xs))


def powers(n: int) -> tuple[int, int]:
    if SPEC:
        requires(n >= 0)
    return power(2, n), power(3, n)


def in_kib(size: int) -> int:
    if SPEC:
        ensures(lambda r: r == size // 1024)
        ensures(powers(3) == (8, 27))
    return size // powers(10)[0]
