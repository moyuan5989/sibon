# sibon: 2027
# id: A1c
# title: augmented assignment changes a list that its right-side call replaced
# cause: non-name-reference
# stage: types
# expect: S416
# fix: a procedure call only as the whole right side of a plain assignment
# run: run()
# cpython: [5, 6]
# model: [6] with the call hoisted
from dataclasses import dataclass

from sibon import Mut


@dataclass
class Box:
    items: list[int]


def swap(box: Mut[Box]) -> list[int]:
    box.items = []
    return [6]


def run() -> list[int]:
    box = Box([5])
    box.items += swap(box)
    return box.items
