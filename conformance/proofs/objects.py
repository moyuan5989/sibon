# sibon: 2027
"""Mutable data classes, their methods, and class invariants."""
from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Annotated

from annotated_types import Ge

from sibon import SPEC, Mut, Own, clone, decreases, done, ensures, ghost, implies, invariant, mutating, old, raises, requires

type Nat = Annotated[int, Ge(0)]


@dataclass(slots=True)
class Bucket:
    capacity: int
    tokens: int = 0

    @invariant
    def valid(self) -> bool:
        return self.capacity >= 1 and 0 <= self.tokens <= self.capacity

    def percent(self) -> int:
        if SPEC:
            ensures(lambda r: 0 <= r <= 100)
        return self.tokens * 100 // self.capacity

    @mutating
    def take(self, n: Nat) -> bool:
        if SPEC:
            ensures(lambda r: r == (old(self.tokens) >= n))
            ensures(self.tokens == old(self.tokens) - (n if old(self.tokens) >= n else 0))
            ensures(self.capacity == old(self.capacity))
        if self.tokens < n:
            return False
        self.tokens -= n
        return True

    @mutating
    def resize(self, capacity: int) -> int:
        if SPEC:
            raises(ValueError, capacity < 1, then=self == old(self))
            ensures(self.capacity == capacity)
            ensures(lambda r: r == old(self.percent()))
        if capacity < 1:
            raise ValueError
        before = self.percent()
        self.capacity = capacity
        self.tokens = min(self.tokens, self.capacity)
        return before

    @mutating
    def fill(self) -> int:
        if SPEC:
            ensures(self.tokens == self.capacity)
            ensures(lambda r: r == self.capacity - old(self.tokens))
        added = 0
        while self.tokens < self.capacity:
            if SPEC:
                invariant(self.capacity == old(self.capacity) and added == self.tokens - old(self.tokens))
                decreases(self.capacity - self.tokens)
            self.tokens += 1
            added += 1
        return added


@dataclass(slots=True)
class Stack:
    items: list[int] = field(default_factory=list[int])

    def size(self) -> int:
        if SPEC:
            ensures(lambda r: r == len(self.items))
        return len(self.items)

    @mutating
    def push(self, x: int) -> None:
        if SPEC:
            ensures(self.items == old(self.items) + [x])
        self.items.append(x)

    @mutating
    def pop(self) -> int:
        if SPEC:
            raises(IndexError, self.size() == 0)
            ensures(lambda r: old(self.items) == self.items + [r])
        return self.items.pop()


@dataclass(slots=True)
class Ledger:
    """A running total next to the entries that it adds up."""
    entries: list[int]
    total: int = 0

    @invariant
    def adds_up(self) -> bool:
        return self.total == sum(self.entries)

    @mutating
    def record(self, amount: Nat) -> None:
        if SPEC:
            ensures(self.total == old(self.total) + amount)
        self.entries.append(amount)
        self.total += amount

    @mutating
    def reset(self) -> int:
        if SPEC:
            ensures(lambda r: r == old(self.total) and self.total == 0)
        self.entries.clear()
        before, self.total = self.total, 0
        return before


@dataclass(slots=True)
class Stock:
    counts: dict[str, int] = field(default_factory=dict)
    sales: int = 0

    @mutating
    def add(self, name: str, n: Nat) -> None:
        if SPEC:
            ensures(self.counts[name] == (old(self.counts[name]) if name in old(self.counts) else 0) + n)
        if name in self.counts:
            self.counts[name] += n
        else:
            self.counts[name] = n

    @mutating
    def sell(self, name: str) -> bool:
        if SPEC:
            ensures(lambda r: self.sales == old(self.sales) + (1 if r else 0))
        if name not in self.counts or self.counts[name] <= 0:
            return False
        self.counts[name] -= 1
        self.sales += 1
        return True


@dataclass(slots=True)
class Pair:
    left: Bucket
    right: Bucket

    @invariant
    def same(self) -> bool:
        return self.left.capacity == self.right.capacity

    @mutating
    def grow(self) -> None:
        if SPEC:
            ensures(self.right.capacity == old(self.left.capacity) + 1)
        self.left.capacity += 1
        self.right.capacity += 1

    @mutating
    def pour(self, n: Nat) -> bool:
        if SPEC:
            ensures(self.left.tokens + self.right.tokens == old(self.left.tokens + self.right.tokens))
        if self.right.tokens + n > self.right.capacity:
            return False
        taken = self.left.take(n)
        if not taken:
            return False
        self.right.tokens += n
        return True


@dataclass(slots=True)
class Node:
    value: int
    next: Node | None = None


@dataclass(frozen=True, slots=True)
class Span:
    start: int
    end: int

    @invariant
    def ordered(self) -> bool:
        return self.start <= self.end

    def length(self) -> int:
        if SPEC:
            ensures(lambda r: r >= 0)
        return self.end - self.start


def build() -> int:
    if SPEC:
        ensures(lambda r: r == 2)
    s = Stack()
    s.push(1)
    s.push(2)
    return s.pop()


def drain(b: Mut[Bucket]) -> int:
    if SPEC:
        ensures(b.tokens == 0)
        ensures(lambda r: r == old(b.tokens))
    n = 0
    while b.tokens > 0:
        if SPEC:
            invariant(n + b.tokens == old(b.tokens))
            decreases(b.tokens)
        b.tokens -= 1
        n += 1
    return n


def average(buckets: list[Bucket]) -> int:
    if SPEC:
        requires(len(buckets) > 0)
        ensures(lambda r: 0 <= r <= 100)
    total = 0
    for b in buckets:
        if SPEC:
            invariant(0 <= total <= 100 * len(done(buckets)))
        total += b.percent()
    return total // len(buckets)


def spend(buckets: Mut[list[Bucket]], i: int) -> int:
    if SPEC:
        requires(0 <= i < len(buckets) and buckets[i].tokens > 0)
        ensures(buckets[i].tokens == old(buckets[i].tokens) - 1)
        ensures(all(buckets[k] == old(buckets)[k] for k in range(len(buckets)) if k != i))
    buckets[i].tokens -= 1
    return buckets[i].percent()


def visit(seen: Mut[dict[str, Stack]], who: str, page: int) -> None:
    if SPEC:
        ensures(who in seen and page in seen[who].items)
    if who not in seen:
        seen[who] = Stack()
    seen[who].push(page)


def emptied(b: Own[Bucket]) -> Bucket:
    if SPEC:
        ensures(lambda r: r.tokens == 0 and r.capacity == old(b.capacity))
    b.tokens = 0
    return b


def compared(b: Bucket) -> bool:
    if SPEC:
        ensures(lambda r: r == (b.tokens == 0))
    other = clone(b)
    other.tokens = 0
    return other == b


def prepend(head: Own[Node | None], value: int) -> Node:
    if SPEC:
        ensures(lambda r: r.value == value and r.next == old(head))
    return Node(value, head)


def count(node: Node | None) -> int:
    if SPEC:
        ensures(lambda r: r >= 0 and (r == 0) == (node is None))
    return 0 if node is None else 1 + count(node.next)


def bump(node: Mut[Node]) -> int:
    if SPEC:
        ensures(node.value == old(node.value) + 1)
        ensures((node.next is None) == (old(node.next) is None))
    node.value += 1
    if node.next is not None:
        node.next.value = node.value
        return node.next.value
    return 0


def cut(node: Mut[Node]) -> bool:
    if SPEC:
        ensures(node.next is None)
        ensures(lambda r: r == (old(node.next) is not None))
    had = node.next is not None
    node.next = None
    return had


def opened(node: Node) -> int:
    if SPEC:
        ensures(lambda r: r == (node.value if node.next is None else node.value + node.next.value))
    match node:
        case Node(value=v, next=None):
            return v
        case Node(value=v, next=Node(value=w)):
            return v + w


def widened(s: Span, n: Nat) -> Span:
    if SPEC:
        ensures(lambda r: r.length() == s.length() + n)
    return replace(s, end=s.end + n)


def covered(spans: tuple[Span, ...]) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    total = 0
    for s in spans:
        if SPEC:
            invariant(total >= 0)
        total += s.length()
    return total


def swap(p: Mut[Pair]) -> None:
    if SPEC:
        ensures(p.left.tokens == old(p.right.tokens) and p.right.tokens == old(p.left.tokens))
    p.left.tokens, p.right.tokens = p.right.tokens, p.left.tokens


@dataclass(slots=True)
class Buffers:
    front: list[int]
    back: list[int]

    @mutating
    def flip(self) -> None:
        if SPEC:
            ensures(self.front == old(self.back) and self.back == old(self.front))
        self.front, self.back = self.back, self.front


def weight(n: int, name: str) -> int:
    return n if name == "a" else 0


@dataclass(slots=True)
class Shelf:
    """The method changes a field that the invariant does not mention."""
    limit: int
    held: dict[str, int]
    orders: dict[str, int]

    @invariant
    def adds_up(self) -> bool:
        return all(n == sum(weight(o, name) for o in self.orders.values()) for name, n in self.held.items())

    @mutating
    def extend(self, n: int) -> None:
        self.limit += n


@ghost
def worth(coins: tuple[int, ...]) -> int:
    return sum(c for c in coins if c > 0)


@dataclass(slots=True)
class Purse:
    """The invariant uses a function that only specifications can call."""
    coins: list[int] = field(default_factory=list[int])
    total: int = 0

    @invariant
    def counted(self) -> bool:
        return self.total == worth(tuple(self.coins)) and implies(len(self.coins) == 0, self.total == 0)

    @mutating
    def put(self, coin: int) -> None:
        if SPEC:
            before = old(self.coins)
            ensures(self.coins == before + [coin])
            ensures(self.total >= worth(tuple(before)))
        self.coins.append(coin)
        if coin > 0:
            self.total += coin


def collect(purse: Mut[Purse], coins: list[int]) -> None:
    if SPEC:
        before = old(purse.coins)
        ensures(purse.coins == before + coins)
    for coin in coins:
        if SPEC:
            so_far = done(coins)
            added = len(so_far)
            invariant(purse.coins == old(purse.coins) + list(so_far))
            invariant(len(purse.coins) == len(old(purse.coins)) + added)
            assert added <= len(coins)
        purse.put(coin)
