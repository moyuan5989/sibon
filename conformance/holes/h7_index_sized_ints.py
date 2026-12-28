# sibon: 2027
# id: H7
# title: integers of 2**63 or more as a count or position raise OverflowError
# cause: builtin-table
# stage: verify
# expect: unproved
# fix: a position has to fit a word; that a repeat count fits is an assumption, see docs/soundness.md
# run: repeat((), 2**63)
# cpython: raises OverflowError
# model: ()
from sibon import SPEC, Mut, ensures, raises, requires


def repeat(xs: tuple[int, ...], n: int) -> tuple[int, ...]:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: len(r) == len(xs) * n)
    return xs * n


def drop(xs: Mut[list[int]], i: int) -> int:
    if SPEC:
        raises(IndexError, not (-len(xs) <= i < len(xs)))
    return xs.pop(i)


def put(xs: Mut[list[int]], i: int, v: int) -> None:
    xs.insert(i, v)
