"""Clauses that are missing in a proof.

If a goal is not proved and no run breaks it, an invariant or the contract of a function may say too little. This puts
guesses into a copy of the module, takes out the ones that a run breaks and the ones that the verifier does not prove,
until the rest holds together, and then looks for the few that the proof needs. It never changes a verdict.
"""
from __future__ import annotations

import ast
import time
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace

from sibon.tool.diag import Diagnostic
from sibon.tool.guess import Facts, Loop, bounds, clauses, for_function, for_loop, loops, measure, parsed, promises, tidy
from sibon.tool.replay.failure import Claim
from sibon.tool.replay.triage import Outcome
from sibon.tool.source import SourceFile
from sibon.tool.surface.blocks import FunctionNode, body_after_docstring, is_spec_block, parse
from sibon.tool.surface.fixes import apply_edits, ensure_import, parses
from sibon.tool.types.check import TypedModule
from sibon.tool.vc.execute import Goal
from sibon.tool.vc.verify import Report

SECONDS = 20                                    # for one function
ROUNDS = 16                                     # of proofs, for the clauses that are found without being asked for
FIRST = 3                                       # of proofs, until all invariants that were guessed hold together
MANY = 120                                      # guesses for one place


@dataclass(frozen=True, slots=True)
class Suggestion:
    """`line`: of the loop or the function that lacks the clause."""
    line: int
    function: str
    clause: str
    in_loop: bool


@dataclass(frozen=True, slots=True)
class Stages:
    """The stages of the checker that the search uses."""
    check: Callable[[SourceFile], list[Diagnostic]]
    verify: Callable[[SourceFile, Sequence[str]], list[Report]]
    run: Callable[[SourceFile, Sequence[str]], dict[str, Outcome]]


@dataclass(frozen=True, slots=True)
class _Place:
    """Where a clause goes: in front of a line. `opens`: there is no `if SPEC:` yet."""
    before: int
    indent: str
    opens: bool


@dataclass(frozen=True, slots=True)
class _Guess:
    place: _Place
    suggestion: Suggestion
    header: int                                 # the line of the loop or of the function


def _place(src: SourceFile, node: ast.For | ast.While | FunctionNode) -> _Place | None:
    body = node.body if isinstance(node, (ast.For, ast.While)) else body_after_docstring(node.body)
    if not body:
        return None
    first = body[0]
    opens = not is_spec_block(first)
    if isinstance(first, ast.If) and not opens:
        first = first.body[0]
    line = src.lines[first.lineno - 1]
    indent = src.indent_of(first.lineno)
    if len(indent) != src.char_col(first.lineno, first.col_offset) or line[len(indent):].startswith("@"):
        return None                             # it is on the line of the header
    return _Place(first.lineno, indent, opens)


@dataclass(frozen=True, slots=True)
class _Lines:
    """Where the guesses are in a module. A loop that may not end is reported at its header, not at its `decreases`."""
    clauses: Mapping[int, _Guess]
    measures: Mapping[int, _Guess]

    def of(self, claim: Goal | Claim) -> _Guess | None:
        """The guess that is wrong if the claim is."""
        return self.clauses.get(claim.span.line) or (self.measures.get(claim.span.line) if claim.kind == "termination" else None)


def _with(src: SourceFile, guesses: Iterable[_Guess]) -> tuple[SourceFile, _Lines]:
    """The module with the guesses in it."""
    at: dict[_Place, list[_Guess]] = {}
    for guess in guesses:
        at.setdefault(guess.place, []).append(guess)
    ordered = sorted(at.items(), key=lambda item: item[0].before)
    out: list[str] = []
    lines: dict[int, _Guess] = {}
    measures: dict[int, _Guess] = {}
    done = 0
    for place, here in ordered:
        out += src.lines[done:place.before - 1]
        done = place.before - 1
        if place.opens:
            out.append(f"{place.indent}if SPEC:\n")
        for guess in here:
            out.append(f"{place.indent}{'    ' * place.opens}{guess.suggestion.clause}\n")
            lines[len(out)] = guess
    for guess in (g for _, here in ordered for g in here if g.suggestion.clause.startswith("decreases(")):
        above = sum(len(here) + place.opens for place, here in ordered if place.before <= guess.header)
        measures[guess.header + above] = guess
    return SourceFile(src.path, "".join([*out, *src.lines[done:]])), _Lines(lines, measures)


@dataclass(frozen=True, slots=True)
class Effort:
    """How far a search goes. `loops`: which invariants are guessed. `all_or_nothing`: only clauses of loops, and only if
    they complete the proof within so many `rounds`. Then as many as possible are left out if the result is to be `short`.
    """
    loops: Callable[[Facts, Loop], Iterator[str]] = for_loop
    all_or_nothing: bool = False
    rounds: int = ROUNDS
    short: bool = True


THOROUGH = Effort()                             # takes as long as `SECONDS`
SIMPLE = Effort(bounds, True)


@dataclass(frozen=True, slots=True)
class Advice:
    """Clauses to add. `left`: how many goals of the function are still open with them."""
    clauses: tuple[Suggestion, ...]
    left: int
    applied: SourceFile | None = None           # the module with them


def infer(src: SourceFile, typed: TypedModule, report: Report, stages: Stages, short: bool = False) -> Report:
    """The verdict on a function with measures and invariants that its loops lack, if it is proved with them.

    The verifier decides about the function with the clauses in it, as if they had been written. A verdict must not
    depend on how fast the machine is, so the search counts proofs and not seconds.
    """
    advice = suggest(src, typed, report, stages, SIMPLE)
    if not advice.clauses:
        advice = suggest(src, typed, report, stages, Effort(all_or_nothing=True, rounds=FIRST, short=short))
    if not advice.clauses:
        return report
    text = advice.applied
    assert text is not None
    proved = next(r for r in stages.verify(text, [report.function]) if r.function == report.function)
    if proved.verdict != "proved":
        return report
    return replace(report, verdict="proved", open=(), goals=proved.goals, tried=0, inferred=tuple((s.line, s.clause) for s in advice.clauses))


def suggest(src: SourceFile, typed: TypedModule, report: Report, stages: Stages, effort: Effort = THOROUGH) -> Advice:
    """Clauses that hold and with which more is proved about a function that no run breaks."""
    end = time.monotonic() + SECONDS
    rounds = 0

    def late(most: int = ROUNDS) -> bool:
        return rounds >= most if effort.all_or_nothing else time.monotonic() > end

    nothing = Advice((), len(report.open))
    base = _imported(src)
    guesses = _guesses(src, base, typed, report, effort)
    if not guesses:
        return nothing
    functions = [report.function, *dict.fromkeys(g.suggestion.function for g in guesses if g.suggestion.function != report.function)]

    def without(broken: Iterable[_Guess | None]) -> list[_Guess]:
        gone = {*map(id, broken)}
        return [g for g in guesses if id(g) not in gone]

    def proofs(kept: Sequence[_Guess]) -> tuple[int, list[_Guess]]:
        """How many goals of the function are open, and the guesses that are proved."""
        nonlocal rounds
        rounds += 1
        text, lines = _with(base, kept)
        found = stages.verify(text, functions)
        silent = {r.function for r in found if r.verdict == "unsupported"}
        if silent & {report.function, *(g.suggestion.function for g in kept)}:      # no goals, so nothing is proved
            if len(kept) < 2 or late():
                return len(report.open), []
            half = len(kept) // 2
            return len(report.open), [g for part in (kept[:half], kept[half:]) for g in proofs(part)[1]]
        failed = {id(lines.of(o.goal)) for r in found for o in r.open}
        left = sum(lines.of(o.goal) is None for r in found for o in r.open if r.function == report.function)
        return left, [g for g in kept if id(g) not in failed]

    while guesses:                              # the ones that mean nothing here
        text, lines = _with(base, guesses)
        found = stages.check(text)
        if not found:
            break
        fewer = without(lines.clauses.get(d.span.line) for d in found)
        if len(fewer) == len(guesses):
            return nothing
        guesses = fewer
    text, lines = _with(base, guesses)
    outcomes = stages.run(text, functions)
    guesses = without(lines.of(claim) for o in outcomes.values() for claim, _ in o.failures)
    while True:
        if not guesses or late(effort.rounds):
            return nothing
        left, held = proofs(guesses)
        if effort.all_or_nothing and left:                     # fewer clauses do not prove more
            return nothing
        if len(held) == len(guesses):
            break
        guesses = held
    if left >= len(report.open):
        return nothing
    size = (len(guesses) + 1) // 2 if effort.short else 0       # leave out as many as possible, the long ones first
    while size and not late():
        ordered = sorted(guesses, key=lambda g: len(g.suggestion.clause))
        for at in range(len(ordered), 0, -size):
            if late():
                break
            gone = {*map(id, ordered[max(0, at - size):at])}
            fewer = [g for g in guesses if id(g) not in gone]   # in the same order: the solver can depend on it
            if fewer and proofs(fewer) == (left, fewer):
                guesses = fewer
        size //= 2
    return Advice(tuple(sorted((g.suggestion for g in guesses), key=lambda s: (s.line, s.clause))), left, _with(base, guesses)[0])


def _imported(src: SourceFile) -> SourceFile:
    """The module with the vocabulary that guesses use."""
    for name in ("SPEC", "invariant", "decreases", "ensures", "done", "old", "calls"):
        src = SourceFile(src.path, apply_edits(src.text, tuple(ensure_import(src, ast.parse(src.text), "sibon", name))))
    return src


def _nodes(tree: ast.Module) -> dict[str, FunctionNode]:
    found = {n.name: n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
    for owner in tree.body:
        if isinstance(owner, ast.ClassDef):
            found |= {f"{owner.name}.{n.name}": n for n in owner.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
    return found


def _guesses(written_as: SourceFile, src: SourceFile, typed: TypedModule, report: Report, effort: Effort) -> list[_Guess]:
    """Guesses for `src`, which is `written_as` with more imports."""
    added = len(src.lines) - len(written_as.lines)
    start = next((n for n, (old, new) in enumerate(zip(written_as.lines, src.lines), 1) if old != new), len(written_as.lines))
    nodes = _nodes(parse(src))
    fields = {n: {f.name: f.ty for f in r.fields} for n, r in typed.module.records.items()}
    written = typed.module.written
    if report.function not in nodes:
        return []
    fn = nodes[report.function]
    found: list[_Guess] = []

    def put(node: ast.For | ast.While | FunctionNode, function: str, clause: str, texts: Iterable[str]) -> None:
        place = _place(src, node)
        if place is None:
            return
        old = {tidy(ast.unparse(s)) for block in node.body if is_spec_block(block) for s in block.body}
        new = dict.fromkeys(tidy(c) for text in texts if parses(c := f"{clause}({text})"))
        found.extend(_Guess(place, Suggestion(node.lineno - added * (node.lineno > start), function, c, clause != "ensures"), node.lineno)
                     for c in [c for c in new if c not in old][:MANY])

    for loop in loops(fn):
        if not clauses(loop, "decreases") and (smaller := measure(loop)) is not None:
            put(loop, report.function, "decreases", [smaller])
        put(loop, report.function, "invariant", effort.loops(Facts(fn, typed.local_types[report.function], fields), loop))
    if effort.all_or_nothing:
        return found
    called = (typed.module.everything.get(name) for name in typed.calls.get(report.function, ()))
    for name in sorted({fn.origin or fn.name for fn in called if fn is not None}):
        callee = written.get(name)
        if name not in nodes or callee is None or callee.trusted or callee.invariant or callee.ghost:
            continue
        put(nodes[name], name, "ensures", for_function(Facts(nodes[name], typed.local_types[name], fields), _wanted(fn, nodes[name], name)))
    return found


def _wanted(caller: FunctionNode, callee: FunctionNode, name: str) -> list[tuple[ast.expr, Mapping[str, ast.expr]]]:
    """What the caller promises, in terms of the parameters of a function that it calls."""
    a = callee.args
    params = [p.arg for p in (*a.posonlyargs, *a.args)]
    found: list[tuple[ast.expr, Mapping[str, ast.expr]]] = []
    for node in ast.walk(caller):
        if isinstance(node, ast.Call) and ast.unparse(node.func).split(".")[-1] == name.split(".")[-1]:
            given = node.args if "." not in name else [node.func.value if isinstance(node.func, ast.Attribute) else node.func, *node.args]
            changes = {ast.unparse(arg): parsed(p) for p, arg in zip(params, given, strict=False)}
            for result, promise in promises(caller):
                found.append((promise, changes | ({result: parsed("r")} if result is not None else {})))
    return found
