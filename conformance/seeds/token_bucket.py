# sibon: 2027
from dataclasses import dataclass
from sibon import invariant, mutating

@dataclass(slots=True)
class Bucket:
    capacity: int
    tokens: int = 0

    @invariant
    def valid(self) -> bool:
        return 0 <= self.tokens <= self.capacity

    @mutating
    def refill(self, n: int) -> None:
        self.tokens = min(self.capacity, self.tokens + max(n, 0))

    @mutating
    def take(self, n: int) -> bool:
        if n < 0 or n > self.tokens:
            return False
        self.tokens -= n
        return True

def admitted(capacity: int, costs: list[int]) -> list[bool]:
    bucket = Bucket(max(capacity, 0))
    out: list[bool] = []
    for cost in costs:
        bucket.refill(2)
        ok = bucket.take(cost)
        out.append(ok)
    return out
