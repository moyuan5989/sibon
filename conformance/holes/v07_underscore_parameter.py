# adder: 2027
# id: V7
# title: `_` as a parameter is read after an assignment that the model drops
# source: implementation review
# cause: name-binding
# stage: types
# expect: S401
# fix: `_` cannot be read, whatever binds it
# run: f(1)
# cpython: 5
# model: 1


def f(_: int) -> int:
    _ = 5
    return _
