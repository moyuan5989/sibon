# adder: 2027
# id: narrowing-after-update
# title: `+=` and `case int() as n` keep what is known of an optional number
# run: main()
# cpython: (0, 6, 7, 0)
# model: (0, 6, 7, 0)


def add(n: int | None) -> int:
    if n is None:
        return 0
    n += 1
    return n


def capture(n: int | None) -> int:
    match n:
        case int() as known:
            return known + 2
        case None:
            return 0


def main() -> tuple[int, int, int, int]:
    return add(None), add(5), capture(5), capture(None)
