# sibon: 2027
"""Recursive data: every function is proved."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from sibon import SPEC, decreases, ensures, invariant, lemma, requires


@dataclass(frozen=True, slots=True)
class Leaf:
    value: int


@dataclass(frozen=True, slots=True)
class Fork:
    left: Tree
    right: Tree


type Tree = Leaf | Fork


@dataclass(frozen=True, slots=True)
class Folder:
    name: str
    size: int
    children: tuple[Folder, ...]


@dataclass(frozen=True, slots=True)
class Node:
    key: int
    left: Node | None
    right: Node | None


def leaves(t: Tree) -> int:
    if SPEC:
        ensures(lambda r: r >= 1)
    match t:
        case Leaf():
            return 1
        case Fork(left, right):
            return leaves(left) + leaves(right)


def mirrored(t: Tree) -> Tree:
    if SPEC:
        ensures(lambda r: leaves(r) == leaves(t))
    match t:
        case Leaf():
            return t
        case Fork(left, right):
            return Fork(mirrored(right), mirrored(left))


def mapped(t: Tree, f: Callable[[int], int]) -> Tree:
    if SPEC:
        ensures(lambda r: leaves(r) == leaves(t))
    match t:
        case Leaf(v):
            return Leaf(f(v))
        case Fork(left, right):
            return Fork(mapped(left, f), mapped(right, f))


@lemma
def mirrored_twice(t: Tree) -> None:
    if SPEC:
        ensures(mirrored(mirrored(t)) == t)
        match t:
            case Leaf():
                pass
            case Fork(left, right):
                mirrored_twice(left)
                mirrored_twice(right)


def valid(f: Folder) -> bool:
    return f.size >= 0 and all(valid(c) for c in f.children)


def total(f: Folder) -> int:
    return f.size + total_of(f.children)


def total_of(fs: tuple[Folder, ...]) -> int:
    return 0 if len(fs) == 0 else total(fs[0]) + total_of(fs[1:])


def depth(f: Folder) -> int:
    if SPEC:
        ensures(lambda r: r >= 1)
    return 1 + max([depth(c) for c in f.children], default=0)


def renamed(f: Folder, prefix: str) -> Folder:
    return Folder(prefix + f.name, f.size, tuple(renamed(c, prefix) for c in f.children))


def names(root: Folder) -> list[str]:
    found: list[str] = []
    waiting = [root]
    while len(waiting) > 0:
        if SPEC:
            decreases(waiting)
        folder = waiting.pop()
        found.append(folder.name)
        waiting.extend(folder.children)
    return found


def has(t: Node | None, key: int) -> bool:
    if t is None:
        return False
    return key == t.key or has(t.left, key) or has(t.right, key)


def inserted(t: Node | None, key: int) -> Node:
    if SPEC:
        ensures(lambda r: has(r, key))
    if t is None:
        return Node(key, None, None)
    if key < t.key:
        return Node(t.key, inserted(t.left, key), t.right)
    if key > t.key:
        return Node(t.key, t.left, inserted(t.right, key))
    return t


def leftmost(t: Node) -> int:
    if SPEC:
        ensures(lambda r: has(t, r))
        decreases(t)
    return t.key if t.left is None else leftmost(t.left)


def spine(t: Node | None) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    count = 0
    while t is not None:
        if SPEC:
            decreases(t)
            invariant(count >= 0)
        count += 1
        t = t.left
    return count


def total_of_numbers(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(xs))
    return 0 if len(xs) == 0 else xs[0] + total_of_numbers(xs[1:])


def countdown(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == 0)
    return 0 if n == 0 else countdown(n - 1)


def merged(xs: tuple[int, ...], ys: tuple[int, ...]) -> tuple[int, ...]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs) + len(ys))
    if len(xs) == 0:
        return ys
    if len(ys) == 0:
        return xs
    if xs[0] <= ys[0]:
        return (xs[0],) + merged(xs[1:], ys)
    return (ys[0],) + merged(xs, ys[1:])
