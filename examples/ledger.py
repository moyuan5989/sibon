# sibon: 2027
"""Owned mutable state: in-place updates at run time, value semantics in proofs."""
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge

from sibon import SPEC, Mut, ensures, invariant, lemma, mutating, old, raises, requires


def total(balances: Mapping[str, int]) -> int:
    return sum(balances.values())


def transfer(balances: Mut[dict[str, int]], src: str, dst: str, amount: int) -> None:
    """`balances` is borrowed exclusively: the caller's dict is updated in place, and no other
    name can reach it during the call. Callers reason as if a new dict had been returned."""
    if SPEC:
        requires(amount > 0 and src != dst)
        raises(KeyError, src not in balances or dst not in balances, then=balances == old(balances))
        raises(ValueError, src in balances and balances[src] < amount, then=balances == old(balances))
        ensures(balances == old(balances) | {src: old(balances)[src] - amount, dst: old(balances)[dst] + amount})
        ensures(total(balances) == total(old(balances)))
    if balances[src] < amount:                  # both `raises` conditions can hold at once; either exit is allowed
        raise ValueError("insufficient funds")
    balances[dst] += amount
    balances[src] -= amount


@dataclass(slots=True)
class Bucket:
    """A token bucket. Not frozen, so instances are owned: exactly one name reaches each bucket."""
    capacity: Annotated[int, Ge(1)]
    tokens: int
    stamp: int

    @invariant
    def well_formed(self) -> bool:
        return 0 <= self.tokens <= self.capacity

    @mutating
    def take(self, now: int, refill_per_tick: Annotated[int, Ge(0)]) -> bool:
        if SPEC:
            requires(now >= self.stamp)
            ensures(self.stamp == now and self.capacity == old(self.capacity))
            ensures(lambda ok: ok == (min(old(self).capacity,
                                          old(self).tokens + (now - old(self).stamp) * refill_per_tick) >= 1))
            ensures(lambda ok: self.tokens + (1 if ok else 0) == min(old(self).capacity, old(self).tokens + (now - old(self).stamp) * refill_per_tick))
        self.tokens = min(self.capacity, self.tokens + (now - self.stamp) * refill_per_tick)
        self.stamp = now
        if self.tokens >= 1:
            self.tokens -= 1
            return True
        return False


@lemma
def sum_append(xs: tuple[int, ...], x: int) -> None:
    """A theorem and its proof by induction. Ghost code: it is never executed."""
    if SPEC:
        ensures(sum(xs + (x,)) == sum(xs) + x)
    if len(xs) > 0:
        sum_append(xs[1:], x)
