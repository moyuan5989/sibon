# adder: 2027
# id: R4
# title: a tuple pattern matches a list
# source: docs/research/06_spec_review.md R4
# cause: representation
# stage: types
# expect: S410
# fix: spec 3.5, no tuple pattern on a subject that may be a list
# run: main()
# cpython: (1, 1)
# model: (1, 2)


def kind(x: list[int] | tuple[int, int]) -> int:
    match x:
        case (_, _):
            return 1
        case _:
            return 2


def main() -> tuple[int, int]:
    return (kind((1, 2)), kind([1, 2]))
