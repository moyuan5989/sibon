# adder: 2027
"""Class invariants with quantifiers, for each of the results of `gather_all`."""
from dataclasses import dataclass

from adder import SPEC, ensures, invariant, requires
from adder.aio import gather_all


@dataclass(frozen=True, slots=True)
class Votes:
    counts: tuple[int, int]

    @invariant
    def some(self) -> bool:
        return any(n >= 1 for n in self.counts)

    @invariant
    def none_negative(self) -> bool:
        return all(n >= 0 for n in self.counts)


@dataclass(frozen=True, slots=True)
class Round:
    votes: Votes
    others: tuple[Votes, ...]

    @invariant
    def smaller(self) -> bool:
        return all(self.votes.counts[0] >= v.counts[0] for v in self.others)


async def vote(side: int) -> Votes:
    if SPEC:
        ensures(lambda v: v.counts == ((0, 1) if side == 0 else (1, 0)))
    return Votes((0, 1)) if side == 0 else Votes((1, 0))


async def alone(n: int) -> Round:
    if SPEC:
        requires(n >= 1)
        ensures(lambda r: r.votes.counts == (n, 0) and len(r.others) == 1)
    return Round(Votes((n, 0)), (Votes((n - 1, 1)),))


async def both() -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    votes = await gather_all(vote(side) for side in [0, 1])
    return votes[0].counts[0] + votes[1].counts[1]


async def rounds(sizes: tuple[int, ...]) -> list[Round]:
    if SPEC:
        requires(all(n >= 1 for n in sizes))
        ensures(lambda r: len(r) == len(sizes) and all(x.votes.counts[0] >= 1 for x in r))
        ensures(lambda r: all(x.others[0].counts[0] <= x.votes.counts[0] for x in r))
    return await gather_all(alone(n) for n in sizes)
