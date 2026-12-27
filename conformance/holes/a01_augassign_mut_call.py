# adder: 2027
# id: A1
# title: augmented assignment stores into a container its right-side call replaced
# source: design review
# cause: non-name-reference
# stage: types
# expect: S416
# fix: a procedure call only as the whole right side of a plain assignment
# run: run()
# cpython: [0]
# model: [6] in Python's order, [1] with the call hoisted
from dataclasses import dataclass

from adder import mutating


@dataclass(slots=True)
class Acc:
    items: list[int]

    @mutating
    def reset(self) -> int:
        self.items = [0]
        return 1

    @mutating
    def step(self) -> None:
        self.items[0] += self.reset()


def run() -> list[int]:
    a = Acc([5])
    a.step()
    return a.items
