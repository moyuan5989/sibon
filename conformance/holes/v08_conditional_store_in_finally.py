# adder: 2027
# id: V8
# title: a name assigned on one path through `finally` counts as assigned
# source: docs/research/08_implementation_review.md V8
# cause: flow-state
# stage: types
# expect: S402
# fix: spec 3.1, the state after `finally` is the state at its end
# run: f(False)
# cpython: raises UnboundLocalError
# model: no such state


def f(c: bool) -> int:
    n = 0
    try:
        n += 1
    finally:
        if c:
            x = n
    return x
