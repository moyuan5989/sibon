"""What the author of a proof wants to know about an open goal: which part of it is open, and what is known there."""
from __future__ import annotations

import ast
from collections.abc import Mapping, Sequence
from dataclasses import replace

from sibon.tool.source import SourceFile
from sibon.tool.types.check import TypedModule
from sibon.tool.vc.execute import Goal
from sibon.tool.vc.module import Context
from sibon.tool.vc.state import Known
from sibon.tool.vc.terms import Term
from sibon.tool.vc.theory import symbols_of
from sibon.tool.vc.verify import Fact, Obligations, Report, View, decide, goal_names, obligations

MOST = 12                                       # facts about one goal


def explain(src: SourceFile, typed: TypedModule, reports: Sequence[Report]) -> list[Report]:
    """Add a view to the open goals that no counterexample explains."""
    context = Context(src, typed, parts={r.function: frozenset(r.parts) for r in reports})
    result: list[Report] = []
    for report in reports:
        if any(o.example is None for o in report.open):
            context.known = {}
            [item] = obligations(context, {report.function})
            report = report if item.unsupported else _explained(context, item, report, context.known)
        result.append(report)
    return result


def _explained(context: Context, item: Obligations, report: Report, known: Mapping[Term, Known]) -> Report:
    names = goal_names(item.goals)
    goals = dict(zip(names, item.goals, strict=True))
    left = {o.name for o in report.open if (goal := goals.get(o.name)) is not None and (goal.kind, goal.text) == (o.goal.kind, o.goal.text)}
    if len(left) < len(report.open):                            # these are the goals of a program with other clauses
        return report
    numbers = {i: name for i, name in enumerate(names) if name in left}
    asked = [(o.name, goals[o.name], n) for o in report.open if o.example is None for n in range(len(goals[o.name].parts))]
    answers = decide(context, [(replace(g, facts=(*g.facts, *(c for _, c in g.parts[:n])), claim=g.parts[n][1]), item.axioms) for _, g, n in asked])
    parts: dict[str, list[str]] = {}
    for (name, goal, n), answer in zip(asked, answers, strict=True):
        if answer != "proved":
            parts.setdefault(name, []).append(goal.parts[n][0])
    loops = {(n.lineno, n.col_offset + 1) for n in ast.walk(context.functions[item.function].node) if isinstance(n, ast.For | ast.While)}
    views = {o.name: replace(_view(goals[o.name], tuple(parts.get(o.name, ())), known, numbers),
                             in_loop=o.goal.kind == "class invariant" and (o.goal.span.line, o.goal.span.col) in loops)
             for o in report.open if o.example is None}

    def relies(goal: Goal) -> tuple[Term, ...]:
        return tuple(f for f in goal.facts if (origin := _origin(f, known)[0]) is not None and origin.goal in numbers)

    after = [(name, goal, used) for name, goal in goals.items() if name not in left and (used := relies(goal))]
    alone = decide(context, [(replace(goal, facts=tuple(f for f in goal.facts if f not in used)), item.axioms) for _, goal, used in after])
    return replace(report, open=tuple(replace(o, view=views.get(o.name)) for o in report.open),
                   conditional=tuple(name for (name, *_), answer in zip(after, alone, strict=True) if answer != "proved"))


def _origin(fact: Term, known: Mapping[Term, Known]) -> tuple[Known | None, bool]:
    """Where a fact comes from, and whether it holds only on some of the ways that lead to it."""
    sometimes = False
    while (found := known.get(fact)) is None and fact.op == "=>":
        fact, sometimes = fact.args[1], True
    return found, sometimes


def _view(goal: Goal, left: tuple[str, ...], known: Mapping[Term, Known], numbers: Mapping[int, str]) -> View:
    about = symbols_of([goal.claim])
    found: dict[Fact, int] = {}
    for fact in goal.facts:
        origin, sometimes = _origin(fact, known)
        if origin is None or origin.goal is not None and origin.goal not in numbers and origin.kind != "assertion":
            continue                                            # a goal that the checker makes up, and that is proved
        if sometimes and origin.kind in ("if", "else"):
            continue                                            # after a branch: it holds where it holds
        name = numbers.get(origin.goal, "") if origin.goal is not None else ""
        shown = Fact(origin.span, origin.text, origin.kind, name, sometimes)
        found[shown] = max(found.get(shown, 0), len(about & symbols_of([fact])))
    best = set(sorted(found, key=lambda f: -found[f])[:MOST])
    return View(left, max(len(goal.parts), 1), tuple(f for f in found if f in best), len(found) - len(best))
