# adder: 2027
# id: construct-after-reading
# title: a tuple takes over a list after all its parts are evaluated
# run: main()
# cpython: ([1, 2], 2)
# model: ([1, 2], 2)


def main() -> tuple[list[int], int]:
    xs = [1, 2]
    return (xs, len(xs))
