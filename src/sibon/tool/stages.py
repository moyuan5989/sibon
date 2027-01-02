"""The checker's stages in order. A stage runs only on files that the earlier ones accept."""
from __future__ import annotations

import ast
import re
import sys
from collections.abc import Callable, Collection, Generator, Iterable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import replace
from functools import cache, lru_cache, partial

from sibon.tool.bir.borrow import check_borrows
from sibon.tool.bir.ir import FunctionBody
from sibon.tool.bir.lower import lower_module
from sibon.tool.diag import Diagnostic, Edit, Fix
from sibon.tool.invariants import guesses, strongest, weakened
from sibon.tool.replay.failure import Counterexample
from sibon.tool.replay.triage import Outcome, Task, proved_by_running, recursive_callees, refute, run_callers, screened, search_all
from sibon.tool.source import Found, SourceFile, Span
from sibon.tool.suggest import Advice, Stages, Suggestion, infer, suggest
from sibon.tool.surface import agree
from sibon.tool.surface.blocks import contract_block, is_spec_block
from sibon.tool.surface.fixes import ensure_import
from sibon.tool.surface.link import FOUND, Packed, load_imports, packed, parts, unpacked
from sibon.tool.surface.names import SPECIAL_METHODS
from sibon.tool.surface.subset import check_source
from sibon.tool.types.check import TypedModule, check_types
from sibon.tool.types.symbols import Function, decorator_names
from sibon.tool.types.ty import NONE, Record, Union
from sibon.tool.vc.contracts import clauses
from sibon.tool.vc.execute import Goal
from sibon.tool.vc.explain import explain
from sibon.tool.vc.module import MODULE, Context
from sibon.tool.vc.solver import asking_once
from sibon.tool.vc.terms import Unsupported
from sibon.tool.vc.parts import verify_all
from sibon.tool.vc.verify import ACCEPTED, Report, View, evidence, look_inside, unproved, verify


# Enough for an expression with thousands of operands; the default of 1000 is not.
RECURSION_LIMIT = 50_000
_FOUND = re.compile(rf"\w+\.{FOUND}(\d+)")
type _Key = tuple[tuple[tuple[str, str], ...], tuple[tuple[int, str, int, int], ...], tuple[tuple[str, str, str], ...]]     # a program

FEWER_RUNS = 10                                 # one in so many is enough to drop wrong guesses about loops


@contextmanager
def deep_recursion() -> Generator[None]:
    saved = sys.getrecursionlimit()
    sys.setrecursionlimit(max(saved, RECURSION_LIMIT))
    try:
        yield
    finally:
        sys.setrecursionlimit(saved)


def check(src: SourceFile, syntax_only: bool = False) -> list[Diagnostic]:
    try:
        with deep_recursion():
            return _check(src, syntax_only)
    except (RecursionError, MemoryError):           # the parser raises MemoryError for the same reason
        return [Diagnostic("X003", Span(src.path, 1, 1, 1, 1), "the code is nested too deeply to check")]


def _check(src: SourceFile, syntax_only: bool) -> list[Diagnostic]:
    if syntax_only:
        return check_source(src)
    linked, unresolved = load_imports(src)
    found = [d for part in parts(linked) for d in check_source(part)] or unresolved
    if found:
        return found
    typed = check_types(linked)
    found = list(typed.diagnostics) or check_borrows(linked, _bodies(linked, typed), readers(linked, typed))[0]
    return [replace(d, message=linked.shown(d.message), fix=d.fix if d.fix is None or _writable(linked, d.fix) else None) for d in found]


def _bodies(src: SourceFile, typed: TypedModule) -> list[FunctionBody]:
    """What the borrow checker reads. A function whose calls are replaced can return a part of an argument."""
    return [body for name, body in lower_module(src, typed).items() if name not in typed.replaced]


def readers(src: SourceFile, typed: TypedModule) -> dict[str, Fix | None]:
    """The methods that only read their object although it can change, each with the edit that makes it `@mutating`, if it can be."""
    found: dict[str, Fix | None] = {}
    for name, fn in typed.module.written.items():
        owner, marks = typed.module.records.get(name.rpartition(".")[0]), {*decorator_names(fn.node)}
        if owner is not None and owner.mutable and fn.params and fn.params[0].mode == "ro" and "staticmethod" not in marks:
            start = src.node_range(fn.node)[0]
            edits = Edit(start, start, "@mutating\n" + " " * fn.node.col_offset), *ensure_import(src, typed.tree, "sibon", "mutating")
            only_reads = marks & {"property", "invariant", "ghost", "lemma"} or fn.node.name in SPECIAL_METHODS
            found[name] = None if only_reads else Fix(f"put `@mutating` above `{fn.node.name}`", edits)
    return found


def _writable(src: SourceFile, fix: Fix) -> bool:
    """Whether a fix uses only names that the module has."""
    return all(src.shown(e.text) == e.text for e in fix.edits)


def _shown_outcome(src: SourceFile, outcome: Outcome) -> Outcome:
    failures = tuple((replace(c, text=src.shown(c.text)), replace(e, call=src.shown(e.call), what=src.shown(e.what))) for c, e in outcome.failures)
    loose = None if outcome.loose is None else Counterexample(src.shown(outcome.loose.call), src.shown(outcome.loose.what))
    return replace(outcome, failures=failures, loose=loose, unfinished=None if outcome.unfinished is None else src.shown(outcome.unfinished))


def _shown(src: SourceFile, report: Report) -> Report:
    """With the names that the user knows."""
    def said(text: str) -> str:
        return src.shown(agree.shown(_FOUND.sub(lambda name: f"`{src.found[int(name[1])].claim}`", text)))

    def call(example: Counterexample | None) -> Counterexample | None:
        return None if example is None else replace(example, call=said(example.call), what=said(example.what))

    def view(known: View | None) -> View | None:
        return None if known is None else replace(known, left=tuple(map(said, known.left)), facts=tuple(replace(f, text=said(f.text)) for f in known.facts))

    left = tuple(replace(o, goal=replace(o.goal, text=said(o.goal.text)), example=call(o.example), view=view(o.view)) for o in report.open)
    used = dict.fromkeys(zip(map(said, report.relies_on), report.defined_at, strict=True))
    return replace(report, open=left, relies_on=tuple(n for n, _ in used), defined_at=tuple(at for _, at in used), trusts=tuple(map(src.shown, report.trusts)),
                   reason=src.shown(report.reason), fails=call(report.fails),
                   unfinished=None if report.unfinished is None else src.shown(report.unfinished))


def prove(src: SourceFile, only: Collection[str] | None = None, short: bool = False, explained: bool = False) -> list[Report]:
    """Verify the functions of a file in which `check` finds nothing, and look for counterexamples to what is not proved.

    `short`: take the time to leave out what a proof does not need of the clauses that were found for it.
    `explained`: say what is known where a goal is open.
    """
    with deep_recursion(), asking_once():
        src = replace(src, found=invariants(src))
        linked = load_imports(src)[0]
        return _prove(src, linked, check_types(linked), only, short, explained)


def _prove(src: SourceFile, linked: SourceFile, typed: TypedModule, only: Collection[str] | None, short: bool = False,
           explained: bool = False) -> list[Report]:
    first = _all_verified(src) if only is None else verify_all(linked, typed, only)
    reports = look_inside(linked, typed, refute(linked, typed, first), _waiting)
    stages = Stages(check, _with_parts(reports), partial(run_contracts, share=FEWER_RUNS))
    reports = [infer(src, typed, r, stages, short) if _waiting(r) else r for r in reports]
    reports = run_callers(linked, typed, reports)
    if explained:
        reports = explain(linked, typed, reports)
    proved = {r.function for r in reports if r.inferred and not r.open}
    bare = {n for n, fn in typed.module.written.items() if _is_bare(fn)} - _definitions(typed)
    agreed = {n.rpartition(".")[0] for n, fn in typed.module.written.items() if agree.complete(fn.node) is not None}     # nobody need declare more
    known = {n: tuple(map(linked.shown, fn.escapes)) for n, fn in typed.module.written.items() if n.rpartition(".")[0] not in agreed}
    return [replace(_shown(linked, _without(r, proved)), bare=r.function in bare,
                    escapes=known.get(r.function, ())) for r in _of_models(linked, typed, reports) if FOUND not in r.function or r.verdict != "proved"]


def _of_models(linked: SourceFile, typed: TypedModule, reports: Sequence[Report]) -> list[Report]:
    """One report for each method of a model, also about the functions that it turns into, and only an open one if the model is imported."""
    functions, found = typed.module.written, dict[str, Report]()
    for report in reports:
        name = agree.shown(report.function)
        if name in functions and agree.complete(functions[name].node) is None or name not in functions:
            found[report.function] = report
        elif report.verdict != "proved" and (name not in found or found[name].verdict == "proved" or not found[name].open):
            found[name] = replace(report, function=name)
        elif report.function == name and name not in found and linked.owns(functions[name].node):
            found[name] = report
    return [*found.values()]


def invariants(src: SourceFile) -> tuple[Found, ...]:
    """The invariants that are not in the source and that the proofs of a module, or of one that it imports, need."""
    with deep_recursion():
        linked = load_imports(replace(src, found=()))[0]
        return _needed(src.path, _hashable(packed(linked)))[0]


def _hashable(program: Packed) -> _Key:
    files, origins, found = program
    return tuple(files), tuple(origins), tuple(found)


@cache
def _needed(path: str, key: _Key) -> tuple[tuple[Found, ...], frozenset[Found]]:
    """The invariants, and guesses that some function breaks even if all others hold. Another module cannot change that."""
    linked = unpacked(key)
    src, *imports = [SourceFile(p.path, p.text) for p in parts(linked)]
    known = [_needed(part.path, _hashable(packed(load_imports(part)[0]))) for part in imports]
    found = tuple(dict.fromkeys(f for some, _ in known for f in some))
    broken = {f for _, some in known for f in some}

    reports = [r for r in _all_verified(replace(src, found=found)) if r.verdict not in ACCEPTED and r.verdict != "unsupported"]
    waiting = {r.function for r in reports}
    if not waiting:
        return found, frozenset(broken)
    files = (*imports, src)
    likely = [f for part in files for f in _likely(replace(part, found=())) if f not in found]
    left = {(r.function, o.name) for r in reports for o in r.open if _is_visible(o.goal)}
    renamed = found and any(o.goal.kind == "class invariant" for r in reports for o in r.open)      # the known ones count too
    for deep in (False, True):
        likely = [*_unbroken(likely, broken)]
        if not likely:
            break
        if deep or renamed:
            left = unproved(_context(replace(src, found=found), deep), waiting, _is_visible, None if renamed else left)
        try:
            more = _enough(files, found, likely, broken, waiting, left, deep)
        except Unsupported:                                     # nobody knows what that function does with the objects
            break
        if more:
            return (*found, *more) if _all_kept(replace(src, found=(*found, *more))) else found, frozenset(broken)
    return found, frozenset(broken)


def _all_kept(src: SourceFile) -> bool:
    """Whether every invariant that was found has a proof, with all others. One without would only be another open goal."""
    return all(_is_visible(o.goal) for r in _all_verified(src) for o in r.open)


def _unbroken(guessed: Sequence[Found], broken: set[Found]) -> tuple[Found, ...]:
    while not broken.isdisjoint(guessed):
        guessed = weakened(guessed, broken)
    return tuple(guessed)


def _context(src: SourceFile, deep: bool = False) -> Context:
    linked = load_imports(src)[0]
    return Context(linked, check_types(linked), deep)


def _is_visible(goal: Goal) -> bool:
    """Whether a goal is about something that is in the source."""
    return goal.kind != "class invariant" or FOUND not in goal.text


def _enough(files: Sequence[SourceFile], known: tuple[Found, ...], likely: Sequence[Found], broken: set[Found], functions: Collection[str],
            left: Collection[tuple[str, str]], deep: bool) -> tuple[Found, ...]:
    """The invariants, among the ones that may hold, that prove some of the goals that are left. Every function in `files` keeps them.

    It starts with the facts that a proof uses when everything likely is true, and adds the ones that are needed to keep those.
    What is not one goes to `broken`.
    """
    guessed = tuple(likely)
    kept: dict[Found, set[Found]] = {}                          # with the facts that the proofs use
    while guessed:
        every = (*known, *guessed)
        numbers = {f"{FOUND}{i}": f for i, f in enumerate(every)}

        def facts(names: Iterable[str], numbers: Mapping[str, Found] = numbers) -> set[Found]:
            return {numbers[n.rpartition(".")[2]] for n in names if FOUND in n} - {*known}

        helped = {key: used for key, (_, used) in evidence(_context(replace(files[-1], found=every), deep), functions, _is_visible, left).items()
                  if used is not None}
        left = helped.keys()                                    # with fewer facts there are no more proofs
        chosen = facts(name for used in helped.values() for name in used)
        contexts: list[Context] = []
        kept = {f: used for f, used in kept.items() if used.issubset(guessed)}
        tried: set[Found] = set()
        while new := chosen - tried:
            tried |= new
            names = {n for n, f in numbers.items() if f in new and f not in kept}
            if names:
                kept |= {f: set() for f in new - kept.keys()}
                contexts = contexts or [_context(replace(part, found=every)) for part in files]
            for context in contexts if names else ():
                for goal, used in evidence(context, None, lambda goal: goal.kind == "class invariant" and goal.text.rpartition(".")[2] in names).values():
                    for f in facts([goal.text]):
                        if used is None:
                            broken.add(f)
                        else:
                            kept[f] |= facts(used)
            chosen |= {used for f in new for used in kept[f]}
        if broken.isdisjoint(chosen):
            some = tuple(f for f in guessed if f in chosen)
            sound = not any(unproved(_context(replace(part, found=(*known, *some))), None, _is_kept) for part in files)
            return some if sound else ()
        guessed = _unbroken(guessed, broken)
    return ()


def _is_kept(goal: Goal) -> bool:
    return FOUND in goal.text


def _likely(src: SourceFile) -> tuple[Found, ...]:
    """What may hold for all objects of the classes of a module."""
    return _screened(src.path, _hashable(packed(load_imports(src)[0])))


@cache
def _screened(path: str, key: _Key) -> tuple[Found, ...]:
    linked = load_imports(SourceFile(path, key[0][0][1]))[0]
    typed = check_types(linked)
    return strongest(screened(linked, typed, guesses(linked, typed.module)))


def effects(src: SourceFile) -> dict[int, str]:
    """What is known about the functions of a file without a clause, by the line of the function: the exceptions that they raise,
    and what they change of the objects that they get, if it is not every field.
    """
    with deep_recursion():
        linked = load_imports(src)[0]
        typed = check_types(linked)
        context = Context(linked, typed)
        found: dict[int, tuple[set[str], set[str]]] = {}
        raised: dict[int, set[str]] = {}
        for name, fn in typed.module.written.items():
            refused = [*fn.escapes, *agree.model_exceptions(fn.node)]
            if linked.owns(fn.node) and refused:
                raised.setdefault(linked.span(fn.node).line, set()).update(map(linked.shown, refused))
            if not linked.owns(fn.node) or not any(p.mode == "mut" for p in fn.params):
                continue
            changed, same = found.setdefault(linked.span(fn.node).line, (set(), set()))     # a subclass can have the same method
            kept = context.unchanged(name)
            for param in fn.params:
                if param.mode == "mut" and isinstance(param.ty, Record):
                    changed |= {f"{param.name}.{f}" for f in context.fields(param.ty) - {*kept[param.name]}}
                    same |= {f"{param.name}.{f}" for f in kept[param.name]}
                elif param.mode == "mut":
                    changed.add(param.name)
    notes = {line: [f"can raise {', '.join(sorted(some))}"] for line, some in sorted(raised.items())}
    for line, (changed, same) in found.items():
        if same - changed:
            notes.setdefault(line, []).append(f"changes only {', '.join(sorted(changed))}" if changed else "changes nothing")
    return {line: "; ".join(some) for line, some in notes.items()}


def _is_bare(fn: Function) -> bool:
    """Whether a function returns or changes something, and nothing says what. A rule without a result says it with `assert` or `raises(E, P)`."""
    block = contract_block(fn.node)
    if fn.result == NONE and any(isinstance(n, ast.Assert) for n in ast.walk(fn.node)):
        return False
    said = block is not None and any(name == "ensures" or name == "raises" and fn.result == NONE and len(clause.args) > 1
                                     for name, clause in clauses(block.body))
    return not (said or fn.name.endswith(".__init__") or fn.ghost or fn.invariant or fn.trusted) and (fn.result != NONE or any(p.mode == "mut" for p in fn.params))


def _definitions(typed: TypedModule) -> set[str]:
    """The functions that a contract calls and that have no loops. Their bodies say what they do."""
    called: set[str] = set()
    for call in (n for block in ast.walk(typed.tree) if isinstance(block, ast.If) and is_spec_block(block) for n in ast.walk(block) if isinstance(n, ast.Call)):
        match call.func:
            case ast.Name(name):
                called.add(name)
            case ast.Attribute(owner, name):
                ty = typed.expr_types.get(owner)
                called |= {f"{ty.name}.{name}"} if isinstance(ty, Record) else {name} if ty is None or isinstance(ty, Union) else set()
            case _:
                pass
    return {n for n, fn in typed.module.written.items()
            if not called.isdisjoint((n, n.split(".")[-1])) and not any(isinstance(s, (ast.For, ast.While)) for s in ast.walk(fn.node))}


def _without(report: Report, proved: Collection[str]) -> Report:
    left = [(n, at) for n, at in zip(report.relies_on, report.defined_at, strict=True) if n not in proved and FOUND not in n]
    return replace(report, relies_on=tuple(n for n, _ in left), defined_at=tuple(at for _, at in left))


def _all_verified(src: SourceFile) -> list[Report]:
    """The first attempt at all functions of a module. The search for invariants and `prove` both need it."""
    linked = load_imports(src)[0]
    return [*_verified_once(src.path, _hashable(packed(linked)))]


@lru_cache(maxsize=2)                           # reports hold on to all facts of their goals
def _verified_once(path: str, key: _Key) -> tuple[Report, ...]:
    linked = unpacked(key)
    typed = check_types(linked)
    return tuple(verify_all(linked, typed, None, proved_by_running(linked, typed)))


def forget() -> None:
    """Drop what this process knows about programs that it has checked."""
    for known in (_needed, _screened, _verified_once):
        known.cache_clear()


def _with_parts(reports: Sequence[Report]) -> Callable[[SourceFile, Collection[str], Callable[[Goal], bool]], list[Report]]:
    """The verifier for a program with more clauses, in which the same helpers are parts of the same functions."""
    parts = {r.function: frozenset(r.parts) for r in reports}

    def verified(src: SourceFile, only: Collection[str], wanted: Callable[[Goal], bool]) -> list[Report]:
        src = load_imports(src)[0]
        return verify(src, check_types(src), only, wanted=wanted, parts=parts)

    return verified


def _waiting(report: Report) -> bool:
    """Whether a function could be right although it is not proved."""
    return report.verdict in ("unproved", "unknown") and report.fails is None and report.function != MODULE


def prove_lines(src: SourceFile, lines: Collection[int], constants: bool) -> list[Report]:
    """Verify only the functions that are defined at these lines of a file, and perhaps its constants and defaults."""
    with deep_recursion(), asking_once():
        src = replace(src, found=invariants(src))
        linked = load_imports(src)[0]
        typed = check_types(linked)
        only = {n for n, fn in typed.module.written.items() if linked.owns(fn.node) and linked.span(fn.node).line in lines}
        return _prove(src, linked, typed, only | {MODULE} if constants else only)


def imported(src: SourceFile) -> list[str]:
    """The files of the modules that a module imports, directly or through others."""
    return [part.path for part in parts(load_imports(src)[0])[1:]]


def advise(src: SourceFile, reports: Sequence[Report]) -> dict[str, Advice]:
    """Clauses that are missing in the functions that are not proved, although no run breaks a goal, and the ones that
    `prove` has found.
    """
    known = {r.function: Advice(tuple(Suggestion(line, r.function, clause, True) for line, clause in r.inferred), r.open) for r in reports if r.inferred}
    waiting = [r for r in reports if _waiting(r)]
    if not waiting:
        return known
    with deep_recursion():
        typed = check_types(load_imports(src)[0])
        found = {r.function: suggest(src, typed, r, Stages(check, _with_parts(reports), run_contracts)) for r in waiting}
    return known | {name: advice for name, advice in found.items() if advice.clauses}


def run_contracts(src: SourceFile, only: Collection[str] | None = None, run_trusted: bool = False, share: int = 1) -> dict[str, Outcome]:
    """Run the functions of a file in which `check` finds nothing, and compare what they do with their contracts.

    A trusted function can do anything on this machine. Without `run_trusted`, its contract answers for it.
    """
    with deep_recursion():
        src = load_imports(src)[0]
        typed = check_types(src)
        functions = {n: fn for n, fn in typed.module.written.items() if src.owns(fn.node) and (only is None or n in only) and agree.shown(n) == n}
        names = [n for n, fn in functions.items() if n not in typed.replaced and (not fn.trusted or run_trusted and not fn.declared)]
        used = _definitions(typed)
        context = Context(src, typed)
        found = search_all(src, typed, [Task(n, recursive_callees(typed, n), run_trusted=run_trusted, share=share, vocabulary=n in used, kept=context.unchanged(n))
                                 for n in names])
        outcomes = [replace(_shown_outcome(src, o), span=src.span(functions[n].node)) for n, o in zip(names, found, strict=True)]
    skipped = {n: Outcome({}, (), 0, reason=f"runs as a part of {', '.join(typed.replaced[n])}" if n in typed.replaced else "implemented by the host"
                          if fn.declared else "trusted and not run; `--run-trusted` runs it") for n, fn in functions.items()}
    return skipped | dict(zip(names, outcomes, strict=True))
