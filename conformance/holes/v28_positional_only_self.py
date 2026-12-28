# sibon: 2027
# id: V28
# title: a mutating method assigns to a positional-only `self`
# cause: name-binding
# stage: L0
# expect: S139
# fix: the receiver is the first positional parameter, also in front of `/`
# run: clear()
# cpython: 1
# model: 0
from dataclasses import dataclass

from sibon import SPEC, ensures, mutating


@dataclass
class Box:
    n: int

    @mutating
    def reset(self, /) -> None:
        if SPEC:
            ensures(self.n == 0)
        self = Box(0)


def clear() -> int:
    b = Box(1)
    b.reset()
    return b.n
