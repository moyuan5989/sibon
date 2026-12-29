# sibon: 2027
"""`forall` and `exists` over all values of a type. Every function is proved."""
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, exists, forall, ghost, implies, lemma, old, requires


@dataclass(frozen=True)
class Leaf:
    value: int


@dataclass(frozen=True)
class Fork:
    left: Tree
    right: Tree


type Tree = Leaf | Fork


def leaves(tree: Tree) -> int:
    if SPEC:
        ensures(lambda r: r >= 1)
    match tree:
        case Leaf():
            return 1
        case Fork(left, right):
            return leaves(left) + leaves(right)


@ghost
def is_multiple(n: int, m: int) -> bool:
    return exists(int, lambda k: n == k * m)


@lemma
def multiples_add(a: int, b: int, m: int) -> None:
    if SPEC:
        requires(is_multiple(a, m) and is_multiple(b, m))
        ensures(exists(int, lambda j: exists(int, lambda k: a == j * m and b == k * m)))


def set_key(d: Mut[dict[str, int]], key: str, value: int) -> None:
    if SPEC:
        ensures(d[key] == value)
        ensures(forall(str, lambda k: implies(k != key, (k in d) == (k in old(d)) and d.get(k, 0) == old(d).get(k, 0))))
    d[key] = value


@ghost
def same_members(xs: list[int], ys: list[int]) -> bool:
    return forall(int, lambda x: (x in xs) == (x in ys))


@lemma
def same_members_is_transitive(xs: list[int], ys: list[int], zs: list[int]) -> None:
    if SPEC:
        requires(same_members(xs, ys) and same_members(ys, zs))
        ensures(same_members(xs, zs))


@lemma
def every_tree_has_leaves() -> None:
    if SPEC:
        ensures(forall(Tree, lambda t: leaves(t) >= 1))


def find(xs: list[int], wanted: int) -> bool:
    if SPEC:
        ensures(lambda r: r == exists(int, lambda i: 0 <= i < len(xs) and xs[i] == wanted))
    for i in range(len(xs)):
        if xs[i] == wanted:
            return True
    return False


@lemma
def pairs(xs: list[tuple[int, str]]) -> None:
    if SPEC:
        requires(forall(int, lambda n: forall(str, lambda s: implies((n, s) in xs, n > 0))))
        ensures(all(n > 0 for n, _ in xs))
