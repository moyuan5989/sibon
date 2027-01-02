"""Search for counterexamples in processes of their own. The checker itself never runs the code that it checks."""
from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
from collections.abc import Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import Any

from sibon.tool.replay.failure import Claim, Counterexample
from sibon.tool.source import Found, SourceFile, Span
from sibon.tool.surface.blocks import is_private, is_spec_block
from sibon.tool.surface.link import packed
from sibon.tool.types.check import TypedModule, components
from sibon.tool.types.helpers import helpers
from sibon.tool.types.symbols import Function
from sibon.tool.types.ty import Record
from sibon.tool.vc.terms import MOST_BITS
from sibon.tool.vc.verify import Report

SECONDS = 15                                    # the search ends by itself before that, if it can
_START = f"import sys; sys.path.insert(0, {str(Path(__file__).resolve().parents[3])!r}); " \
    "from sibon.tool.replay.search import main; main()"


@dataclass(frozen=True, slots=True)
class Task:
    """`claims`: what to refute. None: anything that is wrong. `share`: do only one run in so many."""
    function: str
    recursive: tuple[str, ...]
    claims: tuple[Claim, ...] | None = None
    run_trusted: bool = False
    share: int = 1
    vocabulary: bool = False                    # a contract uses the function, so its body is a definition
    kept: Mapping[str, tuple[str, ...]] = field(default_factory=dict[str, tuple[str, ...]])     # the fields of its parameters that it cannot change
    parts: tuple[str, ...] = ()                 # helpers in which an error is one of this function, see `vc/parts.py`
    screened: tuple[str, ...] = ()              # claims about `self` to try with the objects that calls make, and nothing else to do


@dataclass(frozen=True, slots=True)
class Outcome:
    """`refuted` maps positions in `claims` to counterexamples. `failures`: what breaks none of the claims."""
    refuted: Mapping[int, Counterexample]
    failures: tuple[tuple[Claim, Counterexample], ...]
    runs: int | None                            # None: the process ended without saying
    unfinished: str | None = None
    reason: str | None = None
    raised: int = 0
    unreached: tuple[int, ...] = ()
    loose: Counterexample | None = None         # another outcome that the contract allows
    promises: int = 0
    compared: int = 0
    uncompared: str | None = None
    span: Span | None = None                    # of the function
    traced: bool = False
    answered: bool = False                      # a contract answered for a trusted function


def recursive_callees(typed: TypedModule, function: str) -> tuple[str, ...]:
    """The functions that `function` calls and that can call it back."""
    component = components(typed.calls)
    return tuple(sorted(n for n in typed.calls.get(function, ()) if component.get(n) == component.get(function)))


def refute(src: SourceFile, typed: TypedModule, reports: Sequence[Report]) -> list[Report]:
    """Look for a counterexample to every goal that is not proved."""
    functions = {n for n, fn in typed.module.written.items() if not fn.trusted}
    waiting = [r for r in reports if r.open and r.function in functions and r.verdict != "contradictory"]
    tasks = [Task(r.function, recursive_callees(typed, r.function), tuple(Claim(o.goal.kind, o.goal.span, o.goal.text) for o in r.open), parts=r.parts)
             for r in waiting]
    outcomes = {r.function: o for r, o in zip(waiting, search_all(src, typed, tasks), strict=True)}
    known = typed.module.written
    return [r if r.function not in outcomes else replace(r, verdict="proved", open=(), relies_on=(), defined_at=(), trusts=(), ran=True)
            if _settles(known[r.function], outcomes[r.function]) else _with_outcome(r, outcomes[r.function]) for r in reports]


def run_callers(src: SourceFile, typed: TypedModule, reports: Sequence[Report]) -> list[Report]:
    """The proof of a public function can rely on a private one that fails for some arguments. Its runs show whether they can occur."""
    broken = {r.function for r in reports if r.verdict == "refuted" and is_private(r.function)}
    waiting = [r for r in reports if r.verdict == "proved" and not is_private(r.function) and broken & {*r.relies_on}]
    outcomes = search_all(src, typed, [Task(r.function, recursive_callees(typed, r.function)) for r in waiting])
    failed = {r.function: replace(r, verdict="unproved", tried=o.runs or 0, raised=o.raised, fails=o.failures[0][1])
              for r, o in zip(waiting, outcomes, strict=True) if o.failures}
    return [failed.get(r.function, r) for r in reports]


def proved_by_running(src: SourceFile, typed: TypedModule) -> frozenset[str]:
    """The functions of a module that have only one run, in which nothing is wrong. For a solver they can be the hardest."""
    names = [n for n, fn in typed.module.written.items() if fn.origin is None and src.owns(fn.node) and not fn.trusted and _has_one_run(fn)]
    outcomes = search_all(src, typed, [Task(n, recursive_callees(typed, n)) for n in names])
    return frozenset(n for n, outcome in zip(names, outcomes, strict=True) if _settles(typed.module.written[n], outcome))


def _has_one_run(fn: Function) -> bool:
    """A function without parameters, in which a run checks everything: there are no proof steps."""
    return not fn.params and not (fn.effect or fn.is_async or fn.lemma or fn.ghost) and not any(is_spec_block(s) for s in ast.walk(fn.node) if isinstance(s, ast.stmt))


def _settles(fn: Function, outcome: Outcome) -> bool:
    """Whether the run of a function proves it."""
    return _has_one_run(fn) and outcome.runs == 1 and not (outcome.raised or outcome.answered or outcome.refuted or outcome.failures or outcome.unfinished or outcome.reason)


def _with_outcome(report: Report, outcome: Outcome) -> Report:
    left = tuple(replace(o, status="refuted", example=outcome.refuted[i]) if i in outcome.refuted else o
                 for i, o in enumerate(report.open))
    return replace(report, open=left, verdict="refuted" if outcome.refuted else report.verdict, tried=outcome.runs or 0, raised=outcome.raised,
                   unfinished=outcome.unfinished, fails=outcome.failures[0][1] if outcome.failures else None)


def search_all(src: SourceFile, typed: TypedModule, tasks: Sequence[Task]) -> list[Outcome]:
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(_search, _requests(src, typed, tasks)))


def screened(src: SourceFile, typed: TypedModule, guesses: Sequence[Found]) -> list[Found]:
    """The guesses that hold for all objects of their classes that calls make."""
    by_class: dict[str, list[Found]] = {}
    for guess in guesses:
        by_class.setdefault(guess.cls, []).append(guess)
    methods = {c: next((n for n, fn in typed.module.written.items() if n.startswith(f"{c}.") and fn.params and isinstance(ty := fn.params[0].ty, Record)
                        and ty.name == c and not (fn.trusted or fn.ghost or fn.invariant or n.endswith(".__init__"))), None) for c in by_class}
    tasks = [Task(n, (), screened=tuple(g.claim for g in by_class[c])) for c, n in methods.items() if n is not None]
    found: list[Found] = []
    for task, request in zip(tasks, _requests(src, typed, tasks), strict=True):
        try:
            ended = subprocess.run([sys.executable, "-I", "-c", _START], input=request, capture_output=True, text=True, timeout=SECONDS)
        except subprocess.TimeoutExpired:
            continue
        if ended.returncode == 0:
            found += [by_class[task.function.partition(".")[0]][i] for i in json.loads(ended.stdout)]
    return found


def _requests(src: SourceFile, typed: TypedModule, tasks: Sequence[Task]) -> list[str]:
    tree = ast.parse(src.text)
    said = {id(n) for s in ast.walk(tree) if isinstance(s, ast.Raise) or isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) for n in ast.walk(s)}
    constants = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and id(n) not in said]
    shared = {"program": packed(src), "numbers": sorted({c for c in constants if type(c) is int and c.bit_length() <= MOST_BITS}),
              "texts": sorted({c for c in constants if isinstance(c, str)}), "helpers": sorted(helpers(typed)),
              "passed": sorted(typed.passed), "escapes": {n: fn.escapes for n, fn in typed.module.written.items() if fn.escapes}}
    return [json.dumps(shared | asdict(task)) for task in tasks]


def _search(request: str) -> Outcome:
    try:
        ended = subprocess.run([sys.executable, "-I", "-c", _START], input=request, capture_output=True, text=True, timeout=SECONDS)
        output, said = ended.stdout, ended.stderr.strip().splitlines()
        reason = f"the search ended with code {ended.returncode}{f': {said[-1]}' if said else ''}"
    except subprocess.TimeoutExpired as error:
        output = error.stdout.decode() if isinstance(error.stdout, bytes) else error.stdout or ""
        reason = f"stopped after {SECONDS} s"
    refuted: dict[int, Counterexample] = {}
    failures: list[tuple[Claim, Counterexample]] = []
    for line in output.splitlines():
        try:
            item: dict[str, Any] = json.loads(line)
        except json.JSONDecodeError:            # the process was stopped while it was printing
            break
        if "call" not in item:
            item["unreached"] = tuple(item["unreached"])
            item["loose"] = Counterexample(*item["loose"]) if item["loose"] is not None else None
            if item["traced"]:
                refuted = {n: replace(e, reached=bool(e.reached)) for n, e in refuted.items()}
                failures = [(c, replace(e, reached=bool(e.reached))) for c, e in failures]
            return Outcome(refuted, tuple(failures), **item)
        example = Counterexample(item["call"], item["failure"]["what"], item["reached"] or None)
        if item["claim"] is not None:
            refuted[item["claim"]] = example
        else:
            first = item["failure"]["claims"][0]
            claim = Claim(first["kind"], Span(**first["span"]), first["text"])
            failures = [(c, e) for c, e in failures if c != claim or not item["reached"]] + [(claim, example)]
    return Outcome(refuted, tuple(failures), None, reason=reason)
