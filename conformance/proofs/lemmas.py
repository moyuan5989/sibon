# sibon: 2027
"""Lemmas whose proofs need induction, which the checker does by itself: every function is proved."""
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, ensures, lemma, requires


def power(b: int, n: int) -> int:
    if SPEC:
        requires(n >= 0)
    return 1 if n == 0 else b * power(b, n - 1)


@lemma
def exponents_add_up(b: int, m: int, n: int) -> None:
    if SPEC:
        requires(m >= 0 and n >= 0)
        ensures(power(b, m) * power(b, n) == power(b, m + n))


@dataclass(frozen=True, slots=True)
class Empty:
    pass


@dataclass(frozen=True, slots=True)
class Node:
    head: int
    tail: Chain


type Chain = Empty | Node


def join(a: Chain, b: Chain) -> Chain:
    match a:
        case Empty():
            return b
        case Node(x, rest):
            return Node(x, join(rest, b))


def reverse(a: Chain) -> Chain:
    match a:
        case Empty():
            return a
        case Node(x, rest):
            return join(reverse(rest), Node(x, Empty()))


@lemma
def last_becomes_first(a: Chain, x: int) -> None:
    if SPEC:
        ensures(reverse(join(a, Node(x, Empty()))) == Node(x, reverse(a)))


@lemma
def twice_is_nothing(a: Chain) -> None:
    if SPEC:
        ensures(reverse(reverse(a)) == a)
    if isinstance(a, Node):
        last_becomes_first(reverse(a.tail), a.head)
