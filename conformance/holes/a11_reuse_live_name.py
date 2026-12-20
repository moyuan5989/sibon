# adder: 2027
# id: A11
# title: a for target reuses a live local
# source: docs/research/05_design_review.md A11
# cause: name-binding
# stage: L0
# expect: S126
# fix: DESIGN 4.2, names bound by for, except as, with and case are fresh in the function
# run: last((1, 2, 3))
# cpython: 3
# model: 0 with a block-scoped loop variable


def last(xs: tuple[int, ...]) -> int:
    x = 0
    for x in xs:
        pass
    return x
