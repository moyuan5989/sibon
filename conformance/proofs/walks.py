# sibon: 2027
"""Loops that follow the links of a recursive data class, and defaults that call functions."""
from __future__ import annotations

from dataclasses import dataclass, field

from sibon import SPEC, decreases, ensures, invariant


@dataclass(slots=True)
class Node:
    value: int
    next: Node | None


@dataclass(slots=True)
class Tree:
    value: int
    left: Tree | None
    right: Tree | None


def last(n: Node) -> int:
    node = n
    while node.next is not None:
        if SPEC:
            decreases(node)
        node = node.next
    return node.value


def length(n: Node | None) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
        ensures(lambda r: (r == 0) == (n is None))
    count = 0
    node = n
    while node is not None:
        if SPEC:
            invariant(count >= 0)
            invariant(count > 0 or node == n)
            invariant(count == 0 or n is not None)
            decreases(node)
        count += 1
        node = node.next
    return count


def find(t: Tree, x: int) -> bool:
    node: Tree | None = t
    while node is not None and node.value != x:
        if SPEC:
            decreases(node)
        node = node.left if x < node.value else node.right
    return node is not None


def first_number() -> int:
    if SPEC:
        ensures(lambda r: r == 100)
    return 100


@dataclass(frozen=True, slots=True)
class Ticket:
    owner: str
    number: int = field(default_factory=first_number)


def issue(owner: str) -> Ticket:
    if SPEC:
        ensures(lambda r: r.number == 100)
    return Ticket(owner)


def reissue(owner: str, times: int) -> Ticket:
    if SPEC:
        decreases(times)
    return Ticket(owner, times) if times <= 0 else reissue(owner, times - 1)
