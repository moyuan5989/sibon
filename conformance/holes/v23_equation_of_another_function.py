# adder: 2027
# id: V23
# title: an equation about a variable of one function is a fact in the next function
# cause: flow-state
# stage: verify
# expect: unproved
# fix: what is known about the constants of a function goes when their numbers are used again
# run: fee(0, 0, 1)
# cpython: 1
# model: 0
from adder import SPEC, ensures


def next_page(page: int) -> int:
    if SPEC:
        ensures(lambda r: r == page + 1)
    following = page + 1
    return following


def fee(page: int, following: int, amount: int) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    cost = amount
    if following == page + 1:
        cost = 0
    return cost
