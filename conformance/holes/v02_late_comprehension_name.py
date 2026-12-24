# adder: 2027
# id: V2
# title: a clause reads a name that a later clause binds
# source: docs/research/08_implementation_review.md V2
# cause: name-binding
# stage: types
# expect: S402
# fix: spec 3.4, all targets of a comprehension are local to it
# run: f([1, 2], 2)
# cpython: raises UnboundLocalError
# model: 12 elements, with the parameter `z` in `range(z)`


def f(xs: list[int], z: int) -> list[int]:
    return [x + z for x in xs for y in range(z) for z in range(3)]
