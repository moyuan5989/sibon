# sibon: 2027
# id: fix-A11
# title: keep the last element in a separate variable
# run: last((1, 2, 3))
# cpython: 3
# model: 3


def last(xs: tuple[int, ...]) -> int:
    result = 0
    for x in xs:
        result = x
    return result
