# adder: 2027
# id: A5
# title: a @mutating method calls a method of self while the invariant is broken
# source: docs/research/05_design_review.md A5
# cause: invariant
# stage: verify
# expect: unproved
# fix: DESIGN 4.8, the invariant must hold at every call that passes self
# run: Bucket(10, 5).rescale(20)
# cpython: raises ZeroDivisionError
# model: 50 (the invariant capacity >= 1 is assumed inside percent)
from dataclasses import dataclass

from adder import invariant, mutating


@dataclass(slots=True)
class Bucket:
    capacity: int
    tokens: int

    @invariant
    def valid(self) -> bool:
        return self.capacity >= 1 and 0 <= self.tokens <= self.capacity

    def percent(self) -> int:
        return self.tokens * 100 // self.capacity

    @mutating
    def rescale(self, capacity: int) -> int:
        self.capacity = 0
        before = self.percent()
        self.capacity = max(1, capacity)
        self.tokens = min(self.tokens, self.capacity)
        return before
