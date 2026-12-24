# adder: 2027
# id: V1
# title: `break` keeps what was known before the `finally` block that it runs
# source: docs/research/08_implementation_review.md V1
# cause: flow-state
# stage: borrow
# expect: S503
# fix: spec 3.1, a `break` leaves with the state after `finally`
# run: main()
# cpython: (2, 2)
# model: (2, 1)


def twice() -> tuple[list[int] | None, list[int] | None]:
    best: list[int] | None = None
    while True:
        best = None
        try:
            break
        finally:
            best = [1]
    return best, best


def main() -> tuple[int, int]:
    first, second = twice()
    if first is not None:
        first.append(2)
    return (0 if first is None else len(first)), (0 if second is None else len(second))
