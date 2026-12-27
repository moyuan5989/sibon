# adder: 2027
# id: A3
# title: += on a borrowed list writes through to the caller
# source: design review
# cause: non-name-reference
# stage: borrow
# expect: S505
# fix: x += y on list/set/dict is a mutation and needs Mut or ownership
# run: caller()
# cpython: (2, [5, 1])
# model: (2, [5])


def grow(xs: list[int]) -> int:
    xs += [1]
    return len(xs)


def caller() -> tuple[int, list[int]]:
    ys = [5]
    n = grow(ys)
    return (n, ys)
