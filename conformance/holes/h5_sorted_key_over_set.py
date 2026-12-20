# adder: 2027
# id: H5
# title: sorted with a key over a set leaks iteration order through ties
# source: docs/research/05_design_review.md H5
# cause: representation
# stage: types
# expect: reject
# fix: DESIGN 4.4, sets only go to order-independent consumers
# run: (first_by_parity(frozenset((1, 9))), first_by_parity(frozenset((9, 1))))
# cpython: (1, 9)
# model: equal arguments give equal results


def first_by_parity(s: frozenset[int]) -> int:
    for x in sorted(s, key=lambda v: v % 2):
        return x
    return -1
