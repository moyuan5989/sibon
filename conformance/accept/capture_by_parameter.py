# sibon: 2027
# id: fix-H4
# title: pass the value instead of capturing a loop-body variable
# run: running((1, 2, 3))
# cpython: 6
# model: 6


def add(acc: int, y: int) -> int:
    return acc + y


def running(xs: tuple[int, ...]) -> int:
    acc = 0
    for x in xs:
        acc = add(acc, x)
    return acc
