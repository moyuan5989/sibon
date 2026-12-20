# adder: 2027
# id: A6
# title: a match capture reuses a live local and survives a failed guard
# source: docs/research/05_design_review.md A6
# cause: non-name-reference
# stage: L0
# expect: S126
# fix: DESIGN 4.2, names bound by a pattern must be fresh in the function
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
