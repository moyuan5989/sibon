# sibon: 2027
# id: recursive-record
# title: a match on a record that contains itself
# run: main()
# cpython: (14, 3)
# model: (14, 3)
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Num:
    value: int


@dataclass(frozen=True, slots=True)
class Add:
    left: Expr
    right: Expr


@dataclass(frozen=True, slots=True)
class Mul:
    left: Expr
    right: Expr


type Expr = Num | Add | Mul


def value(e: Expr) -> int:
    match e:
        case Num(n):
            return n
        case Add(Num(0), other):
            return value(other)
        case Add(left, right):
            return value(left) + value(right)
        case Mul(left, right):
            return value(left) * value(right)


def depth(e: Expr) -> int:
    match e:
        case Num():
            return 1
        case Add(left, right):
            return 1 + max(depth(left), depth(right))
        case Mul(left, right):
            return 1 + max(depth(left), depth(right))


def main() -> tuple[int, int]:
    e = Add(Num(2), Mul(Num(3), Num(4)))
    return value(e), depth(e)
