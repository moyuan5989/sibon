# adder: 2027
# id: SC5
# title: a record without a generated __eq__ compares by identity
# source: docs/decisions/0003-dataclass-options.md
# cause: representation
# stage: L0
# expect: S129
# fix: DESIGN 4.8, records take no dataclass option besides frozen and slots
# run: same()
# cpython: False
# model: True
from dataclasses import dataclass


@dataclass(frozen=True, slots=True, eq=False)
class Point:
    x: int


def same() -> bool:
    return Point(1) == Point(1)
