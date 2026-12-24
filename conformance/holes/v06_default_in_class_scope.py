# adder: 2027
# id: V6
# title: a field default names a member of the class, not the constant
# source: docs/research/08_implementation_review.md V6
# cause: name-binding
# stage: types
# expect: S403
# fix: spec 3.1, a default in a class body does not use the name of a member
# run: D().x
# cpython: 5
# model: 10
from dataclasses import dataclass

LIMIT = 10


@dataclass(frozen=True, slots=True)
class D:
    LIMIT: int = 5
    x: int = LIMIT
