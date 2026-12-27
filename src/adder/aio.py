"""Structured concurrency for Adder (design sketch, edition 2027-draft).

`gather` and `gather_all` are the only way for Adder code to run things concurrently. Both are
constructs the checker knows: the calls must be written directly in the argument list, and the
borrow rule is applied to all their arguments together, so two children can never reach the same
mutable value unless both only read it.

The sequential model, which is what the prover sees:

1. every argument of every child is evaluated first, in source order (for `gather_all`, the whole
   generator expression), and no child has run yet;
2. the children run one after another in index order, each to its own exit;
3. the exits are merged: an abort wins, else the lowest-numbered failure is raised, else all
   results are returned.

Note that step 2 does not stop at the first failure. This is not what deleting `async` and
`await` from the source would give.

Run-time behaviour, chosen to match the model:

* both functions are plain `def`s, so the children exist once the call expression has been
  evaluated, not when the awaitable it returns first runs;
* every child runs to completion; a failing child does not cancel its siblings;
* the caller resumes only when all children are done, so no child outlives the call;
* an abort (cancellation from outside, MemoryError, RecursionError, KeyboardInterrupt, SystemExit, and
  `BrokenContract` from a guarded capability, also inside an exception group) wins over ordinary failures.

The answers a capability gives may depend on the schedule; nothing here can prevent that.
"""
from __future__ import annotations

import asyncio
from collections.abc import Awaitable, Callable, Generator, Iterable
from typing import Any, cast, overload

from adder.errors import BrokenContract

__all__ = ["gather", "gather_all"]


def _is_abort(failure: BaseException) -> bool:
    if isinstance(failure, BaseExceptionGroup):
        group = cast("BaseExceptionGroup[BaseException]", failure)
        return any(_is_abort(inner) for inner in group.exceptions)
    return not isinstance(failure, Exception) or isinstance(failure, (MemoryError, RecursionError, BrokenContract))


def _discard(kid: Awaitable[Any]) -> None:
    """Close a child that will never be awaited, so that it does not warn when collected."""
    close = getattr(kid, "close", None)
    if close is not None:
        close()


async def _run_all(kids: list[Awaitable[Any]], limit: int | None) -> list[Any]:
    gate = asyncio.Semaphore(limit) if limit is not None else None

    async def run(kid: Awaitable[Any]) -> Any:
        if gate is None:
            return await kid
        async with gate:
            return await kid

    tasks: list[asyncio.Future[Any]] = []
    try:
        for kid in kids:                               # under an eager task factory a child's first
            tasks.append(asyncio.ensure_future(run(kid)))   # step runs here and may raise an abort
        if tasks:
            await asyncio.wait(tasks)                  # ALL_COMPLETED: failures do not cancel siblings
    except GeneratorExit:                              # the caller is being closed: nothing may be awaited
        for task in tasks:
            task.cancel()
        raise
    except BaseException:                              # an abort is passing through the caller
        for task in tasks:
            task.cancel()
        if tasks:
            await asyncio.gather(*tasks, return_exceptions=True)   # leave no child running behind
        for kid in kids:
            _discard(kid)                              # children that never started
        raise
    failures = [asyncio.CancelledError() if task.cancelled() else task.exception() for task in tasks]
    for failure in failures:
        if failure is not None and _is_abort(failure):
            raise failure
    for failure in failures:
        if failure is not None:
            raise failure
    return [task.result() for task in tasks]


class _Call[R]:
    """What `gather` and `gather_all` return: an awaitable whose children already exist."""

    __slots__ = ("_kids", "_limit", "_shape", "_used")

    def __init__(self, kids: list[Awaitable[Any]], limit: int | None, shape: Callable[[list[Any]], R]) -> None:
        self._kids = kids
        self._limit = limit
        self._shape = shape
        self._used = False

    async def _go(self) -> R:
        return self._shape(await _run_all(self._kids, self._limit))

    def __await__(self) -> Generator[Any, None, R]:
        self._used = True
        return self._go().__await__()

    def close(self) -> None:
        if not self._used:
            self._used = True
            for kid in self._kids:
                _discard(kid)


@overload
def gather[A, B](a: Awaitable[A], b: Awaitable[B], /) -> Awaitable[tuple[A, B]]: ...
@overload
def gather[A, B, C](a: Awaitable[A], b: Awaitable[B], c: Awaitable[C], /) -> Awaitable[tuple[A, B, C]]: ...
@overload
def gather[A, B, C, D](
    a: Awaitable[A], b: Awaitable[B], c: Awaitable[C], d: Awaitable[D], /
) -> Awaitable[tuple[A, B, C, D]]: ...
@overload
def gather[A, B, C, D, E](
    a: Awaitable[A], b: Awaitable[B], c: Awaitable[C], d: Awaitable[D], e: Awaitable[E], /
) -> Awaitable[tuple[A, B, C, D, E]]: ...
@overload
def gather[A, B, C, D, E, F](
    a: Awaitable[A], b: Awaitable[B], c: Awaitable[C], d: Awaitable[D], e: Awaitable[E], f: Awaitable[F], /
) -> Awaitable[tuple[A, B, C, D, E, F]]: ...
def gather(*children: Awaitable[Any]) -> Awaitable[tuple[Any, ...]]:
    """Run two to six calls concurrently and return their results in order."""
    return _Call(list(children), None, tuple)


def gather_all[T](children: Iterable[Awaitable[T]], /, *, limit: int | None = None) -> Awaitable[list[T]]:
    """Run one call per element concurrently and return the results in order.

    `limit`, at least 1, bounds how many run at once. It changes the schedule, never the result.
    The iterable is consumed here, at the call, so every child's arguments are evaluated before
    any child runs, also when this call is itself a child of another `gather`.
    """
    if limit is not None and limit < 1:
        raise ValueError("gather_all: limit must be at least 1")
    kids: list[Awaitable[Any]] = []
    try:
        for kid in children:
            kids.append(kid)
    except BaseException:
        for kid in kids:
            _discard(kid)
        raise
    return _Call(kids, limit, list)
