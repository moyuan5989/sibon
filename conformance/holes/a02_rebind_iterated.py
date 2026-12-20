# adder: 2027
# id: A2
# title: the iterated variable is moved and rebound inside its own loop
# source: docs/research/05_design_review.md A2
# cause: non-name-reference
# stage: borrow
# expect: reject
# fix: DESIGN 4.3 O11, the loop forbids modifying, moving and rebinding the iterated root
# run: count([1, 2, 3])
# cpython: 8
# model: 3
from adder import Own


def grow(xs: Own[list[int]]) -> list[int]:
    if len(xs) < 8:
        xs.append(0)
    return xs


def count(xs: Own[list[int]]) -> int:
    n = 0
    for x in xs:
        n += 1
        xs = grow(xs)
    return n
