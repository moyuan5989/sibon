# adder: 2027
# id: AH3
# title: StopIteration cannot cross a coroutine frame
# source: docs/research/06_async_review.md AH3
# cause: builtin-table
# stage: L0
# expect: S118
# fix: DESIGN 4.5, user code raises only from a closed list of builtin exceptions
# run: head_or((), 7)
# cpython: raises RuntimeError
# model: 7
from adder import SPEC, ensures, raises


def head(xs: tuple[int, ...]) -> int:
    if SPEC:
        raises(StopIteration, len(xs) == 0)
    if len(xs) == 0:
        raise StopIteration
    return xs[0]


async def first(xs: tuple[int, ...]) -> int:
    if SPEC:
        raises(StopIteration, len(xs) == 0)
    return head(xs)


async def head_or(xs: tuple[int, ...], default: int) -> int:
    if SPEC:
        ensures(lambda r: r == (xs[0] if len(xs) > 0 else default))
    try:
        return await first(xs)
    except StopIteration:
        return default
