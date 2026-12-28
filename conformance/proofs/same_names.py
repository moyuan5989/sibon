# sibon: 2027
"""Functions that use the same names, and in which the same equations hold under different conditions."""
from sibon import SPEC, ensures


def next_page(page: int) -> int:
    if SPEC:
        ensures(lambda r: r == page + 1)
    following = page + 1
    return following


def fee(page: int, following: int, amount: int) -> int:
    if SPEC:
        ensures(lambda r: r == (0 if following == page + 1 else amount))
    cost = amount
    if following == page + 1:
        cost = 0
    return cost


def last_page(page: int, following: int) -> bool:
    if SPEC:
        ensures(lambda r: r == (following != page + 1))
    match following:
        case n if n == page + 1:
            return False
        case _:
            return True


def pages(page: int, following: int) -> int:
    if SPEC:
        ensures(lambda r: r >= 1)
    count = 1
    if page > 0 and following == page + 1:
        count = 2
    return count
