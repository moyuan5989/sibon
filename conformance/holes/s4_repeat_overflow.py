# adder: 2027
# id: SC4
# title: string repetition overflows although the count fits a machine word
# source: docs/decisions/0002-overflow-is-an-abort.md
# cause: builtin-table
# stage: L0
# expect: S117
# fix: DESIGN 4.5, OverflowError is an abort and cannot be caught
# run: size("ab", 2**62)
# cpython: -1
# model: 9223372036854775808


def size(s: str, n: int) -> int:
    try:
        return len(s * n)
    except OverflowError:
        return -1
