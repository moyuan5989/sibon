# adder: 2027
# id: target-index-order
# title: a target index sees the stores of the targets before it
# run: main()
# cpython: (1, [1, 9, 3])
# model: (1, [1, 9, 3])


def main() -> tuple[int, list[int]]:
    xs = [1, 2, 3]
    i = 0
    i, xs[i] = xs[i], 9
    return (i, xs)
