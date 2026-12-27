# adder: 2027
# id: A8
# title: a bound method of a mutable value is kept as a value
# source: design review
# cause: non-name-reference
# stage: types
# expect: S417
# fix: a bound method of a mutable value may only be called on the spot
# run: stale_count()
# cpython: 2
# model: 1


def stale_count() -> int:
    xs = [1, 2]
    g = xs.count
    xs.append(1)
    return g(1)
