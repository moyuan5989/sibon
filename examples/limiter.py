# sibon: 2027
"""An object that changes. Its invariant holds whenever anybody else can see it."""
from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, invariant, mutating, old, requires


@dataclass(slots=True)
class Limiter:
    limit: int
    used: int = 0

    @invariant
    def within_limit(self) -> bool:
        return 0 <= self.used <= self.limit

    def left(self) -> int:
        if SPEC:
            ensures(lambda r: r == self.limit - self.used and r >= 0)      # the invariant gives the second part
        return self.limit - self.used

    @mutating
    def take(self, n: int) -> bool:
        if SPEC:
            requires(n >= 0)
            ensures(lambda ok: ok == (old(self.left()) >= n))
            ensures(self.used == old(self.used) + (n if old(self.left()) >= n else 0))
            ensures(self.limit == old(self.limit))
        if n > self.left():
            return False
        self.used += n
        return True


def admit(limiter: Mut[Limiter], costs: list[int]) -> list[int]:
    """The costs that were admitted, in order."""
    if SPEC:
        requires(all(c >= 0 for c in costs))
        ensures(lambda r: limiter.used == old(limiter.used) + sum(r) and limiter.limit == old(limiter.limit))
        ensures(lambda r: all(c in costs for c in r))
    admitted: list[int] = []
    for cost in costs:
        if SPEC:
            invariant(limiter.used == old(limiter.used) + sum(admitted) and limiter.limit == old(limiter.limit))
            invariant(all(c in costs for c in admitted))
        ok = limiter.take(cost)
        if ok:
            admitted.append(cost)
    return admitted
