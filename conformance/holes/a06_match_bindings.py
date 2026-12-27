# adder: 2027
# id: A6
# title: a match capture reuses a live local and survives a failed guard
# source: design review
# cause: non-name-reference
# stage: L0
# expect: S126
# fix: names bound by a pattern must be fresh in the function
# run: stale((5, 0))
# cpython: 5
# model: 0


def stale(p: tuple[int, int]) -> int:
    x = 0
    match p:
        case (x, y) if y > 0:
            return 1
        case _:
            return x
