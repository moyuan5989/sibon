# adder: 2027
# id: V7
# title: `_` as a parameter is read after an assignment that the model drops
# source: docs/research/08_implementation_review.md V7
# cause: name-binding
# stage: types
# expect: S401
# fix: spec 3.1, `_` cannot be read, whatever binds it
# run: f(1)
# cpython: 5
# model: 1


def f(_: int) -> int:
    _ = 5
    return _
