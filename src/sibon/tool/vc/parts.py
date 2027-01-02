"""Verification of helpers as parts of the methods that call them, see `types/helpers.py`.

On its own, a helper gets an object that satisfies its invariants and has to leave one. If that fails, or if a method calls a
helper while an invariant is broken, the methods are verified again with the bodies of their helpers in the place of the calls.
A helper that fails on its own is right if every method that calls it is.
"""
from __future__ import annotations

from collections.abc import Collection, Mapping
from dataclasses import replace

from sibon.tool.replay.failure import contains
from sibon.tool.source import SourceFile
from sibon.tool.types.check import TypedModule
from sibon.tool.types.helpers import Helper, helpers
from sibon.tool.vc.module import Context
from sibon.tool.vc.verify import ACCEPTED, Open, Report, related, verify


def verify_all(src: SourceFile, typed: TypedModule, only: Collection[str] | None = None, ran: Collection[str] = ()) -> list[Report]:
    """Verify the functions of a module, or `only` some of them."""
    known = helpers(typed)
    calls: dict[str, set[str]] = {}
    for name, helper in known.items():
        for caller in helper.callers:
            calls.setdefault(caller, set()).add(name)
    near = None if only is None else {*only, *(c for n in only if n in known for c in known[n].callers)}
    near = None if near is None else {*near, *(h for n in near for h in _reached(n, calls))}
    reports = verify(src, typed, near, ran)
    alone = {r.function: r for r in reports}
    failing = _failing(known, alone)
    parts = {f: some for f, r in alone.items() if (some := _reached(f, calls))
             and (not some.isdisjoint(failing) or any(o.goal.kind == "class invariant" for o in r.open))}
    if parts:
        within = {r.function: r for r in verify(src, typed, parts, parts=parts) if r.verdict != "unsupported"}
        failing |= _failing(known, within)          # a helper that calls one
        reports = related(Context(src, typed), _chosen(src, typed, alone, within, failing, parts))
    return [r for r in reports if only is None or r.function in only]


def _failing(known: Mapping[str, Helper], reports: Mapping[str, Report]) -> dict[str, Collection[str]]:
    """The helpers in which something is open, with their callers, if nobody else uses them."""
    return {n: h.callers for n, h in known.items() if h.whole and n in reports and reports[n].open and not any(map(_is_result, reports[n].open))}


def _reached(function: str, calls: Mapping[str, Collection[str]]) -> frozenset[str]:
    """The helpers that a function calls, directly or in other helpers."""
    direct = calls.get(function, ())
    return frozenset(direct).union(*(_reached(h, calls) for h in direct))


def _is_result(left: Open) -> bool:
    """Whether a helper may return what its annotation excludes. All functions that can call it know the opposite."""
    return left.goal.kind == "refinement" and left.goal.text == "the returned value"


def _chosen(src: SourceFile, typed: TypedModule, alone: Mapping[str, Report], within: Mapping[str, Report],
            failing: Mapping[str, Collection[str]], parts: Mapping[str, Collection[str]]) -> list[Report]:
    """The reports to show. `failing`: the helpers that fail on their own, and their callers.

    A helper in which something is open for each of its callers has an error of its own.
    """
    def roots(helper: str) -> frozenset[str]:
        """The methods that are verified with the body of a helper, and are not parts of others themselves."""
        return frozenset[str]().union(*(roots(c) if c in failing else {c} for c in failing[helper]))

    def fits(helper: str) -> bool:
        place = src.span(typed.module.written[helper].node)
        return any(c in within and not any(contains(place, o.goal.span) for o in within[c].open) for c in roots(helper))

    settled = {h for h in failing if fits(h)}
    found: list[Report] = []
    for name, report in alone.items():
        new = within.get(name)
        if name in settled:
            report = replace(report, verdict="proved", open=(), part_of=tuple(sorted(roots(name))))
        elif new is not None and (not settled.isdisjoint(parts[name]) or new.verdict in ACCEPTED or len(new.open) <= len(report.open)):
            report = replace(new, parts=tuple(sorted({*new.parts, *parts[name]})))
        found.append(report)
    return found
