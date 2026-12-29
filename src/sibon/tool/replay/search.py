"""Bounded search for arguments that break a specification: every small value first, then random ones.

This runs the program, so the checker starts it as a process of its own, with limits on steps, time and memory.
The request is JSON on the standard input. Results are printed one per line as soon as they are found, and the last
line says how much was tried.
"""
from __future__ import annotations

import copy
import json
import os
import random
import resource
import sys
import threading
import time
from collections import deque
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import asdict, dataclass
from functools import partial
from itertools import chain, islice, zip_longest
from types import CodeType
from typing import Any

from sibon.tool.replay.failure import Claim, Failure
from sibon.tool.replay.loose import Loose
from sibon.tool.replay.program import RUN_STEPS, OutOfSteps, Program, Skipped
from sibon.tool.replay.values import NoValues, Values
from sibon.tool.source import Span
from sibon.tool.surface.link import unpacked

STEPS = 2_000_000                               # of all runs together
SMALL, RANDOM, GROWN = 3_000, 1_000, 2_000      # runs with allowed arguments
MOST_GROWN = 5
RETURNED = 200                                  # runs that returned, to start others from
LARGEST = 40                                    # the total size of small arguments
CANDIDATES = 40_000                             # arguments of either kind, allowed or not
SEED = 2027
MEMORY = 1 << 30
SECONDS = 10
LOOSE, LOOSE_SECONDS = 100, 2.0                 # how many runs with the same end, and how long, to look for another outcome that the contract allows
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
    reason: str | None = None                   # why there was no search, or why it ended early
    raised: int = 0                             # how many of the runs ended with an exception
    unreached: tuple[int, ...] = ()             # lines of a trusted function that no run reached
    loose: tuple[str, str] | None = None        # a call, and another outcome that the contract allows
    promises: int = 0                           # the number of `ensures` clauses
    compared: int = 0                           # runs for which other outcomes were tried
    uncompared: str | None = None               # why there are none


class News:
    """Whether a line of a module has run for the first time."""

    TOOL = sys.monitoring.PROFILER_ID

    def __init__(self, path: str) -> None:
        self.path = path
        self.some = False
        if sys.monitoring.get_tool(self.TOOL) is None:
            sys.monitoring.use_tool_id(self.TOOL, "sibon")
        sys.monitoring.restart_events()
        sys.monitoring.register_callback(self.TOOL, sys.monitoring.events.LINE, partial(self._reached, sys.monitoring.DISABLE))
        sys.monitoring.set_events(self.TOOL, sys.monitoring.events.LINE)

    def _reached(self, once: object, code: CodeType, _: int) -> object:
        self.some |= code.co_filename == self.path
        return once

    def close(self) -> None:
        """Exceptions of a callback during the end of the interpreter would be printed."""
        sys.monitoring.set_events(self.TOOL, 0)

    def taken(self) -> bool:
        some, self.some = self.some, False
        return some


class Search:
    """The arguments to try, and what happened to them."""

    def __init__(self, program: Program, values: Values, share: int = 1, vocabulary: bool = False,
                 kept: Mapping[str, Sequence[str]] | None = None) -> None:
        self.program = program
        self.unchanged = kept or {}
        self.hints = program.watching.hints
        self.values = values
        self.share = share
        self.steps = STEPS // share
        self.runs = 0
        self.raised = 0
        self.unfinished: list[str] = []
        self.failed = self.ended = False
        self.kept: dict[object, list[Sequence[Any]]] = {}       # arguments of runs in which nothing is wrong, by how they end
        self.returned: deque[list[Any]] = deque(maxlen=RETURNED)
        self.further: list[list[Any]] = []                      # the ones that reached a line, or a kind of result, for the first time
        self.known = 0
        self.kinds: set[object] = set()
        self.news = News(program.watching.src.path)
        self.compared = 0
        self.uncompared: str | None = None
        self.loose: tuple[str, str] | None = None
        self.vocabulary = vocabulary

    def look_for_others(self) -> None:
        """After the search, so that it cannot change what the search finds."""
        self.ended = True
        loose = Loose(self.program, self.values, self.unchanged)
        if self.failed or self.vocabulary or not loose.applies:
            return
        end = time.monotonic() + LOOSE_SECONDS
        for args in chain.from_iterable(zip_longest(*self.kept.values())):
            if args is None:
                continue
            if time.monotonic() > end:
                break
            other = loose.other(args)
            self.compared = loose.compared
            self.uncompared = None if loose.compared else "its result depends on trusted functions"
            if other is not None:
                self.loose = self.program.watching.shown(args), other
                break

    def summary(self, reason: str | None = None) -> Summary:
        reason = None if self.ended else reason
        lines = self.program.lines
        return Summary(self.runs, self.unfinished[0] if self.unfinished else None, reason, self.raised,
                       tuple(sorted(lines.left)) if lines is not None and reason is None else (), self.loose, len(self.program.watching.ensures), self.compared, self.uncompared)

    def kinds_of_result(self) -> object:
        """What a run returned and what it changed, without the details."""
        program = self.program
        changed = [now for before, now in zip(program.given, program.now, strict=True) if type(now) is type(before) and now != before]
        return self.values.kind(program.result), *map(self.values.kind, changed)

    def _small(self) -> Iterator[Sequence[Any]]:
        """Arguments by their total size, so that the first ones that fail are among the smallest."""
        for size in range(LARGEST if self.hints else 1):
            yield from self.values.together(self.hints, size)

    def _random(self) -> Iterator[Sequence[Any]]:
        rng = random.Random(SEED)
        while self.hints or self.program.stand_ins.used:        # without parameters, only the answers can vary
            yield [self.values.random(h, rng) for h in self.hints]

    def _grown(self, turn: int) -> Iterator[Sequence[Any]]:
        """Arguments that differ a little from the ones of a run that returned. So the search gets further into a history,
        of which most continuations are errors. It goes on as long as a turn gets further than the one before.
        """
        if turn and len(self.further) == self.known:
            return
        self.known = len(self.further)
        rng = random.Random(SEED + turn)
        while self.hints and self.returned:
            start = self.further if self.further and rng.random() < 0.5 else self.returned
            args = copy.deepcopy(start[-1 - int(len(start) * rng.random() ** 2)])
            for _ in range(rng.choice((1, 1, 2))):
                at = rng.randrange(len(args))
                args[at] = self.values.near(self.hints[at], args[at], rng)
            yield args

    def failing_runs(self) -> Iterator[tuple[str, list[Failure]]]:
        """Every run in which something is wrong, until a limit is reached."""
        for source, runs in ((self._small(), SMALL), (self._random(), RANDOM), *((self._grown(n), GROWN) for n in range(MOST_GROWN))):
            end = self.runs + runs // self.share
            for args in islice(source, CANDIDATES // self.share):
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
        else:
            kept = self.kept.setdefault(self.program.ending, [])
            if not failures and len(kept) < LOOSE:
                kept.append(args)
        self.runs += 1
        self.raised += not self.program.returned
        if self.program.returned:
            self.returned.append(list(args))
            new = self.kinds_of_result()
            if self.news.taken() or new not in self.kinds:
                self.kinds.add(new)
                self.further.append(list(args))
        self.steps -= limit - max(self.program.monitor.steps, 0)
        if failures:
            self.failed = True
            yield self.program.watching.shown(args), failures


def search(trying: Search, claims: Sequence[Claim] | None) -> Iterator[Found | Summary]:
    """A failure for every claim that a run breaks, and the first one that breaks none of them.

    What goes wrong in a run after it breaks a claim can be a consequence, so it only counts if it breaks a claim too.
    Without claims: the first of every distinct failure.
    """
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
    trying.news.close()
    trying.look_for_others()
    yield trying.summary()


def _say(item: Found | Summary) -> None:
    sys.stdout.write(f"{json.dumps(asdict(item))}\n")
    sys.stdout.flush()


def watch(trying: Search, saying: threading.Lock) -> None:
    """End the search when it takes too much memory or time. A single run or value can be what takes it, and macOS does
    not enforce the limits that `setrlimit` sets.
    """
    unit = 1 if sys.platform == "darwin" else 1024
    end = time.monotonic() + SECONDS
    while True:
        large = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * unit > MEMORY
        if large or time.monotonic() > end:
            with saying:
                _say(trying.summary("stopped at 1 GB of memory" if large else f"stopped after {SECONDS} s"))
                os._exit(0)
        time.sleep(0.02)


def main() -> None:
    request = json.load(sys.stdin)
    sys.setrecursionlimit(RECURSION)
    wanted = request["claims"]
    claims = None if wanted is None else [Claim(c["kind"], Span(**c["span"]), c["text"]) for c in wanted]
    src = unpacked(request["program"])
    values = Values(request["numbers"], request["texts"])
    trying = Search(Program(src, request["function"], request["recursive"], values, request["run_trusted"]), values, request["share"],
                    request["vocabulary"], request["kept"])
    saying = threading.Lock()
    threading.Thread(target=watch, args=(trying, saying), daemon=True).start()
    for item in search(trying, claims):
        with saying:
            _say(item)
