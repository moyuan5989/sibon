# sibon: 2027
# id: V22
# title: a class invariant with a quantifier captures the index of the results of `gather_all`
# cause: name-binding
# stage: verify
# expect: unproved
# fix: substitution renames a bound variable that is free in the new term
# run: both()
# cpython: 2
# model: 5
from dataclasses import dataclass

from sibon import SPEC, ensures, invariant
from sibon.aio import gather_all


@dataclass(frozen=True, slots=True)
class Pair:
    a: tuple[int, int]

    @invariant
    def some(self) -> bool:
        return any(x == 1 for x in self.a)


async def make(x: int) -> Pair:
    if SPEC:
        ensures(lambda c: c.a == ((0, 1) if x == 0 else (1, 0)))
    return Pair((0, 1)) if x == 0 else Pair((1, 0))


async def both() -> int:
    if SPEC:
        ensures(lambda r: r == 5)
    cs = await gather_all(make(x) for x in [0, 1])
    return cs[0].a[1] + cs[1].a[0]
