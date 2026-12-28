# sibon: 2027
"""Generic data classes: proved once, used for many types."""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field, replace

from sibon import SPEC, Mut, clone, decreases, done, ensures, ghost, implies, invariant, mutating, old, raises, requires


@dataclass(frozen=True, slots=True)
class Pair[A, B]:
    first: A
    second: B

    def swapped(self) -> Pair[B, A]:
        if SPEC:
            ensures(lambda r: r == Pair[B, A](self.second, self.first))
        return Pair(self.second, self.first)


@dataclass(slots=True)
class Stack[T]:
    items: list[T] = field(default_factory=list[T])
    count: int = 0

    @invariant
    def counted(self) -> bool:
        return self.count == len(self.items)

    @mutating
    def push(self, x: T) -> None:
        if SPEC:
            ensures(self.items == old(self.items) + [x])
        self.items.append(x)
        self.count += 1

    @mutating
    def pop(self) -> T:
        if SPEC:
            raises(IndexError, self.count == 0, then=self == old(self))
            ensures(lambda r: old(self.items) == self.items + [r])
        if self.count == 0:
            raise IndexError()
        self.count -= 1
        return self.items.pop()


@ghost
def recorded[K, V](rows: dict[K, V], log: tuple[Pair[K, V], ...]) -> bool:
    return all(p.first in rows for p in log)


@dataclass(slots=True)
class Table[K, V]:
    """A generic class with parts that are generic."""
    rows: dict[K, V] = field(default_factory=dict[K, V])
    log: list[Pair[K, V]] = field(default_factory=list[Pair[K, V]])

    @invariant
    def complete(self) -> bool:
        return recorded(self.rows, tuple(self.log))

    @mutating
    def put(self, k: K, v: V) -> None:
        if SPEC:
            ensures(self.rows == old(self.rows) | {k: v})
            ensures(self.log == old(self.log) + [Pair(k, v)])
        self.rows[k] = v
        self.log.append(Pair(k, v))


@dataclass(frozen=True, slots=True)
class Node[T]:
    value: T
    rest: Node[T] | None = None


def size[T](n: Node[T] | None) -> int:
    if SPEC:
        decreases(n)
        ensures(lambda r: r >= 0 and (r == 0) == (n is None))
    return 0 if n is None else 1 + size(n.rest)


def move[T](a: Mut[Stack[T]], b: Mut[Stack[T]]) -> None:
    if SPEC:
        requires(len(a.items) > 0)
        ensures(old(a.items) == a.items + [old(a.items)[-1]])
        ensures(b.items == old(b.items) + [old(a.items)[-1]])
    x = a.pop()
    b.push(x)


def three() -> int:
    """The type argument is written, or comes from an annotation."""
    if SPEC:
        ensures(lambda r: r == 3)
    s = Stack[int]()
    s.push(1)
    s.push(3)
    t: Stack[int] = Stack()
    move(s, t)
    return t.pop()


def entered(t: Mut[Table[str, Pair[int, bool]]]) -> int:
    if SPEC:
        ensures(lambda r: r == 4)
        ensures("x" in t.rows)
    t.put("x", Pair(4, True))
    return t.rows["x"].first


def zipped[K, V](keys: Sequence[K], values: Sequence[V]) -> list[Pair[K, V]]:
    if SPEC:
        requires(len(keys) == len(values))
        ensures(lambda r: len(r) == len(keys) and all(r[i] == Pair(keys[i], values[i]) for i in range(len(r))))
    return [Pair(k, v) for k, v in zip(keys, values, strict=True)]


def both[T](f: Callable[[T], T], p: Pair[T, T]) -> Pair[T, T]:
    if SPEC:
        ensures(lambda r: r.first == f(p.first) and r.second == f(p.second))
    return Pair(f(p.first), f(p.second))


def shifted(p: Pair[int, int]) -> int:
    if SPEC:
        ensures(lambda r: r == p.first + p.second + 2)
    q = both(lambda x: x + 1, p)
    return q.first + q.second


def renamed(p: Pair[int, str], name: str) -> Pair[int, str]:
    if SPEC:
        ensures(lambda r: r == Pair(p.first, name))
    return replace(p, second=name)


def kind(x: int | Pair[int, int] | Node[int]) -> int:
    if SPEC:
        ensures(lambda r: implies(isinstance(x, Pair), r == 1))
    match x:
        case Pair():
            return 1
        case Node(value=v):
            return v
        case int():
            return x


def total(ps: list[Pair[int, int]]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(p.first for p in ps))
    n = 0
    for p in ps:
        if SPEC:
            invariant(n == sum(q.first for q in done(ps)))
        n += p.first
    return n


def kept(s: Stack[int]) -> Stack[int]:
    """The original does not change with the copy."""
    if SPEC:
        ensures(lambda r: r.items == s.items + [0] and s == old(s))
    c = clone(s)
    c.push(0)
    return c


def steps[T](x: T, n: int) -> int:
    """It calls itself for another type."""
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == n)
    if n == 0:
        return 0
    return 1 + steps("", n - 1) if n % 2 == 0 else 1 + steps(n, n - 1)


def mapped[A, B](f: Callable[[A], B], xs: tuple[A, ...]) -> tuple[B, ...]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs) and all(r[i] == f(xs[i]) for i in range(len(xs))))
    if len(xs) == 0:
        return ()
    return (f(xs[0]),) + mapped(f, xs[1:])
