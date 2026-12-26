"""Bounded search for arguments that break a specification: every small value first, then random ones.

This runs the program, so the checker starts it as a process of its own, with limits on steps, time and memory.
The request is JSON on the standard input. Results are printed one per line as soon as they are found, and the last
line says how much was tried.
"""
from __future__ import annotations

import json
import os
import random
import resource
import sys
import threading
import time
from collections.abc import Collection, Iterator, Sequence
from dataclasses import asdict, dataclass
from itertools import islice
from typing import Any

from adder.tool.replay.failure import Claim, Failure
from adder.tool.replay.program import RUN_STEPS, OutOfSteps, Program, Skipped
from adder.tool.replay.values import NoValues, Values
from adder.tool.source import SourceFile, Span
from adder.tool.surface.link import unpacked

STEPS = 2_000_000                               # of all runs together
SMALL, RANDOM = 3_000, 1_000                    # runs with allowed arguments
LARGEST = 40                                    # the total size of small arguments
CANDIDATES = 40_000                             # arguments of either kind, allowed or not
SEED = 2027
MEMORY = 1 << 30
SLOW_RUNS = 3                                   # after so many runs without an end, runs get fewer steps
RECURSION = 2_000


@dataclass(frozen=True, slots=True)
class Found:
    """A failure, and the call that shows it. `claim` is the position of the broken claim in the request, if there is one."""
    claim: int | None
    call: str
    failure: Failure


@dataclass(frozen=True, slots=True)
class Summary:
    runs: int
    unfinished: str | None = None               # a call that did not end within its steps
    reason: str | None = None                   # why there was no search
    raised: int = 0                             # how many of the runs ended with an exception
    unreached: tuple[int, ...] = ()             # lines of a trusted function that no run reached


class Search:
    """The arguments to try, and what happened to them."""

    def __init__(self, program: Program, values: Values) -> None:
        self.program = program
        self.hints = program.watching.hints
        self.values = values
        self.steps = STEPS
        self.runs = 0
        self.raised = 0
        self.unfinished: list[str] = []

    def _small(self) -> Iterator[Sequence[Any]]:
        """Arguments by their total size, so that the first ones that fail are among the smallest."""
        for size in range(LARGEST if self.hints else 1):
            yield from self.values.together(self.hints, size)

    def _random(self) -> Iterator[Sequence[Any]]:
        rng = random.Random(SEED)
        while self.hints or self.program.stand_ins.used:        # without parameters, only the answers can vary
            yield [self.values.random(h, rng) for h in self.hints]

    def failing_runs(self) -> Iterator[tuple[str, list[Failure]]]:
        """Every run in which something is wrong, until a limit is reached."""
        for source, runs in ((self._small(), SMALL), (self._random(), RANDOM)):
            end = self.runs + runs
            for args in islice(source, CANDIDATES):
                if self.runs >= end or self.steps <= 0:
                    break
                yield from self._try(args)

    def _try(self, args: Sequence[Any]) -> Iterator[tuple[str, list[Failure]]]:
        limit = RUN_STEPS if len(self.unfinished) < SLOW_RUNS else RUN_STEPS // 50
        failures: list[Failure] = []
        try:
            failures = self.program.run(args, limit)
        except Skipped:
            if self.program.stand_ins.used:                     # looking for an answer takes steps
                self.steps -= limit - max(self.program.monitor.steps, 0)
            return
        except OutOfSteps:
            self.unfinished.append(self.program.watching.brief(args))
        self.runs += 1
        self.raised += not self.program.returned
        self.steps -= limit - max(self.program.monitor.steps, 0)
        if failures:
            yield self.program.watching.shown(args), failures


def search(src: SourceFile, name: str, recursive: Collection[str], values: Values, claims: Sequence[Claim] | None,
           run_trusted: bool) -> Iterator[Found | Summary]:
    """A failure for every claim that a run breaks, and the first one that breaks none of them.

    What goes wrong in a run after it breaks a claim can be a consequence, so it only counts if it breaks a claim too.
    Without claims: the first of every distinct failure.
    """
    trying = Search(Program(src, name, recursive, values, run_trusted), values)
    broken: set[int | None] = set()
    seen: set[Claim] = set()
    try:
        for call, failures in trying.failing_runs():
            explained = False
            for failure in failures:
                if claims is None:
                    if failure.claims[0] not in seen:
                        seen.add(failure.claims[0])
                        yield Found(None, call, failure)
                    continue
                hits: list[int | None] = [*failure.broken(claims)]
                if not hits and explained:
                    continue
                explained = True
                for number in hits or (None,):
                    if number not in broken:
                        broken.add(number)
                        yield Found(number, call, failure)
            if claims is not None and len(broken - {None}) == len(claims):
                break
    except NoValues as error:
        yield Summary(trying.runs, reason=f"no values of the type `{error}`")
        return
    lines = trying.program.lines
    yield Summary(trying.runs, trying.unfinished[0] if trying.unfinished else None, raised=trying.raised,
                  unreached=tuple(sorted(lines.left)) if lines is not None else ())


def _watch_memory() -> None:
    """End the process when it gets too large. macOS does not enforce the limits that `setrlimit` sets."""
    unit = 1 if sys.platform == "darwin" else 1024
    while True:
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * unit > MEMORY:
            os._exit(1)
        time.sleep(0.02)


def main() -> None:
    request = json.load(sys.stdin)
    threading.Thread(target=_watch_memory, daemon=True).start()
    sys.setrecursionlimit(RECURSION)
    wanted = request["claims"]
    claims = None if wanted is None else [Claim(c["kind"], Span(**c["span"]), c["text"]) for c in wanted]
    src = unpacked(request["program"])
    values = Values(request["numbers"], request["texts"])
    for item in search(src, request["function"], request["recursive"], values, claims, request["run_trusted"]):
        print(json.dumps(asdict(item)), flush=True)
