# sibon: 2027
"""Recursive data. A function that calls itself for a part of its argument needs no measure."""
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, ensures


@dataclass(frozen=True, slots=True)
class Leaf:
    pass


@dataclass(frozen=True, slots=True)
class Node:
    left: Tree
    value: int
    right: Tree


type Tree = Leaf | Node


def size(t: Tree) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    match t:
        case Leaf():
            return 0
        case Node(left, _, right):
            return size(left) + 1 + size(right)


def values(t: Tree) -> tuple[int, ...]:
    """From left to right."""
    if SPEC:
        ensures(lambda r: len(r) == size(t))
    match t:
        case Leaf():
            return ()
        case Node(left, value, right):
            return values(left) + (value,) + values(right)


def mirrored(t: Tree) -> Tree:
    if SPEC:
        ensures(lambda r: size(r) == size(t))
    match t:
        case Leaf():
            return t
        case Node(left, value, right):
            return Node(mirrored(right), value, mirrored(left))
