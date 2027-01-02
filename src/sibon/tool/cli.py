"""`sibon` command line.

Exit codes: 0 nothing to report, 1 diagnostics or something without a proof, 2 usage error,
3 only goals for which the solver ran out of resources. `check` says which stages ran.
"""
from __future__ import annotations

import argparse
import difflib
import json
import re
import sys
from collections import Counter
from collections.abc import Iterator, Sequence
from contextlib import nullcontext
from dataclasses import asdict, replace
from importlib import metadata, resources
from pathlib import Path

from sibon.tool import outline
from sibon.tool.diag import Diagnostic, to_json_lines
from sibon.tool.rules import RULES, rules_markdown
from sibon.tool.replay.failure import Counterexample
from sibon.tool.replay.program import RUN_STEPS
from sibon.tool.replay.triage import Outcome
from sibon.tool.source import Found, SourceFile, Span
from sibon.tool.stages import advise, check, deep_recursion, effects, imported, invariants, prove, prove_lines, run_contracts
from sibon.tool.suggest import Advice
from sibon.tool.surface.blocks import is_private
from sibon.tool.surface import fixes
from sibon.tool.vc.module import MODULE
from sibon.tool.vc.solver import SolverMissing, remembering
from sibon.tool.vc.verify import ACCEPTED, Open, Report, View

MAX_FIX_ROUNDS = 200
MOST_DOUBTFUL = 5                               # functions that fail only for objects that no calls were found for, in one answer
MOST_LOOSE = 3                                  # contracts that allow another outcome, in one answer


def iter_files(paths: Sequence[str]) -> Iterator[tuple[Path, bool]]:
    """Yield (file, named_explicitly). Directories are searched for .py files."""
    for raw in paths:
        path = Path(raw)
        if path.is_dir():
            for file in sorted(path.rglob("*.py")):
                if not any(part.startswith(".") for part in file.relative_to(path).parts):
                    yield file, False
        else:
            yield path, True


class Unreadable(Exception):
    """A file that cannot be read as UTF-8 text."""


class NothingToDo(Exception):
    """No file is a Sibon module. That must not look like success."""


def load(path: Path) -> SourceFile:
    try:
        return SourceFile(str(path), path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError) as error:
        raise Unreadable(f"{path}: {error}") from None


def modules(paths: Sequence[str], skipped: list[str] | None = None) -> Iterator[tuple[Path, SourceFile]]:
    """The Sibon modules among the files. Says which of the files that were named are not, and adds them to `skipped`."""
    found = False
    for path, explicit in iter_files(paths):
        src = load(path)
        if src.edition is not None:
            found = True
            yield path, src
        elif explicit:
            print(f"{path}: not a Sibon module (no `# sibon: 2027` first line); skipped", file=sys.stderr)
            if skipped is not None:
                skipped.append(str(path))
    if not found:
        raise NothingToDo(f"no Sibon module (first line `# sibon: 2027`) in {', '.join(paths)}")


def cmd_check(args: argparse.Namespace) -> int:
    args.proofs = not args.fast and not args.syntax_only
    if not args.proofs and (args.suggest or args.fn):
        print(f"{'--suggest' if args.suggest else '--fn'} needs the proofs, which --fast and --syntax-only leave out", file=sys.stderr)
        return 2
    with remembering() if args.proofs and not args.no_cache else nullcontext():
        return _check(args)


def _check(args: argparse.Namespace) -> int:
    all_diags: list[Diagnostic] = []
    reports: list[tuple[Path, Report]] = []
    advice: dict[tuple[Path, str], Advice] = {}
    sources: list[SourceFile] = []
    skipped: list[str] = []
    shared: list[tuple[str, Found]] = []                        # the invariants that the proofs of a file use and that no class has
    for path, src in modules(args.paths, skipped):
        sources.append(src)
        diags = check(src, args.syntax_only)
        all_diags.extend(d for d in diags if d not in all_diags)
        if args.proofs and not diags:
            found = [r for r in prove(src, args.fn and [*args.fn, MODULE], short=args.suggest, explained=bool(args.fn)) if r.function != MODULE or r.verdict != "proved"]
            reports += [(path, r) for r in found]
            if args.suggest:
                advice |= {(path, name): each for name, each in advise(src, found).items()}
            shared += [(src.path, each) for each in invariants(src)]
    named = len(reports)
    if args.proofs and not all_diags:            # `--fn` asks for one function, and what happens on import concerns it too
        reports += dependencies(sources, [] if args.fn else reports)
    reports = settled(reports)
    missing = set(args.fn or ()) - {r.function for _, r in reports}
    if args.proofs and missing and not all_diags:
        print(f"no such function: {', '.join(sorted(missing))}", file=sys.stderr)
        return 2
    if args.json:
        if all_diags:
            print(to_json_lines(all_diags))
        for path, report in reports:
            for record in proof_records(path, report):
                print(json.dumps(record, ensure_ascii=False))
            if (each := advice.get((path, report.function))) is not None:
                for clause in each.clauses:
                    print(json.dumps({"schema": "sibon.suggestion/1", "for": f"{path.stem}.{report.function}", "file": str(path),
                                      **asdict(clause), "open_after": len(each.left)}, ensure_ascii=False))
        for name, fact in shared:
            print(json.dumps({"schema": "sibon.invariant/1", "file": fact.file, "class": fact.cls, "invariant": fact.claim, "used_by": name}, ensure_ascii=False))
        print(json.dumps(end_record(args, sources, skipped, all_diags, reports), ensure_ascii=False))
    else:
        for diag in all_diags:
            print(diag.render())
        whole = bool(args.fn) or args.suggest
        wrong = [] if whole else [r for _, r in reports if errors(r) or fails(r)]
        for report in wrong:
            print(proof_text(replace(report, open=errors(report), fails=report.fails if fails(report) else None, tried=0)), end="")
        for path, report in reports:
            if not (wrong and (report.open or fails(report))):
                print(proof_text(report, whole), end="")
            if (each := advice.get((path, report.function))) is not None:
                print(advice_text(path, report, each), end="")
            if report.verdict == "trusted":
                print(trust_text(report, [r for p, r in reports if p == path]))
        waiting = [r.function for r in (r for _, r in reports) if len(errors(r)) < len(r.open)] if wrong else []
        if waiting:
            print(f"fix these errors first; there are other open goals, which `--fn NAME` shows, in {', '.join(waiting)}")
        files = "file" if len(sources) == 1 else "files"
        summary = f"{len(all_diags)} diagnostic{'s' if len(all_diags) != 1 else ''} in {len(sources)} {files}"
        if args.proofs:
            if args.suggest:
                for fact in dict.fromkeys(fact for _, fact in shared):
                    print(f"{fact.file}: `{fact.claim}` holds for every {fact.cls}")
            for src in sources:
                used = [fact for name, fact in shared if name == src.path]
                if used and not args.suggest:
                    print(f"{src.path}: the proofs use {len(used)} invariants of {', '.join(sorted({f.cls for f in used}))} that the checker found; "
                          "`--suggest` shows them", file=sys.stderr)
                raised = [f"{r.function} ({', '.join(r.escapes)})" for p, r in reports[:named] if str(p) == src.path and r.escapes]
                if raised:
                    print(f"{src.path}: these raise exceptions that no `raises` declares: {', '.join(raised)}", file=sys.stderr)
            searched = any(r.open and r.tried for _, r in reports) and not args.fn and not any(errors(r) or fails(r) for _, r in reports)
            print(f"{summary}; functions: {counted(reports[:named])}"
                  + (f"; in imported modules: {counted(reports[named:])}" if reports[named:] else "")
                  + ("; no calls of public functions were found that fail" if searched and not all_diags else ""), file=sys.stderr)
        else:
            rest = "types, ownership and proofs" if args.syntax_only else "contracts and proofs"
            print(f"{summary} ({rest} not checked)", file=sys.stderr)
    verdicts = {r.verdict for _, r in reports} - ACCEPTED
    conditional = not args.fn and any(r.relies_on for _, r in reports)      # `--fn` asks for one function, whatever the others are
    return 1 if all_diags or verdicts - {"unknown"} else 3 if verdicts else int(conditional)


def end_record(args: argparse.Namespace, sources: Sequence[SourceFile], skipped: Sequence[str], diags: Sequence[Diagnostic],
               reports: Sequence[tuple[Path, Report]]) -> dict[str, object]:
    """The last record says whether there is anything left to do."""
    left = [r for _, r in reports if r.verdict not in ACCEPTED]
    trusted = {name for _, r in reports for name in r.trusts} | {r.function for _, r in reports if r.verdict == "trusted"}
    assumed = [r.function for _, r in reports if r.assumed]
    status = "rejected" if diags else "not proved" if left else "proofs not run" if not args.proofs else \
        "only some functions checked" if args.fn or any(r.relies_on for _, r in reports) else \
        "only some files checked" if skipped else "proved under assumptions" if trusted or assumed else "proved"
    return {"schema": "sibon.end/1", "status": status, "files": [s.path for s in sources], "skipped": [*skipped], "diagnostics": len(diags),
            "verdicts": dict(Counter(r.verdict for _, r in reports)), "left": [r.function for r in left],
            "trusted": sorted(trusted), "assume": sorted(assumed),
            "bare": [r.function for _, r in reports if r.bare and r.verdict == "proved"]}


def counted(reports: Sequence[tuple[Path, Report]]) -> str:
    def label(report: Report) -> str:
        if report.verdict == "refuted" and not errors(report):
            return "refuted, but not by calls of public functions"
        return "only free of errors" if report.bare and report.verdict == "proved" else report.verdict

    found = Counter(label(r) for _, r in reports if r.inferred and not r.open)
    notes = {v: f" ({n} with clauses that the checker found; `--suggest` shows them)" for v, n in found.items()}
    return ", ".join(f"{n} {v}{notes.get(v, '')}" for v, n in Counter(label(r) for _, r in reports).items()) or "none"


def dependencies(sources: Sequence[SourceFile], reports: Sequence[tuple[Path, Report]]) -> list[tuple[Path, Report]]:
    """What the proofs need from imported modules that are not checked themselves: the functions that they rely on, and
    the constants of every module that is imported.
    """
    done = {Path(s.path).resolve() for s in sources}
    waiting: dict[Path, set[int]] = {Path(file): set() for src in sources for file in imported(src)}
    seen: dict[Path, set[int]] = {}
    found: list[tuple[Path, Report]] = []
    new = [*reports]
    while True:
        for _, report in new:
            for span in report.defined_at:
                waiting.setdefault(Path(span.file), set()).add(span.line)
        new.clear()
        for file, lines in waiting.items():
            if file.resolve() not in done and (file not in seen or lines - seen[file]):
                fresh = lines - seen.get(file, set())
                new += [(file, r) for r in prove_lines(load(file), fresh, constants=file not in seen)
                        if r.function != MODULE or r.verdict != "proved"]
                seen.setdefault(file, set()).update(fresh)
        if not new:
            return found
        found += new


def settled(reports: Sequence[tuple[Path, Report]]) -> list[tuple[Path, Report]]:
    """A function can rely on one of another module. Forget those that turned out to be proved in the same run."""
    proved: dict[tuple[Path, int], set[str]] = {}
    for _, report in reports:
        if report.verdict in ACCEPTED:
            proved.setdefault((Path(report.span.file).resolve(), report.span.line), set()).add(report.function)

    def done(name: str, at: Span) -> bool:                      # the copies of an inherited method share their line
        return any(name == f or name.endswith(f".{f}") for f in proved.get((Path(at.file).resolve(), at.line), ()))

    found: list[tuple[Path, Report]] = []
    for path, report in reports:
        left = [(n, s) for n, s in zip(report.relies_on, report.defined_at, strict=True) if not done(n, s)]
        found.append((path, replace(report, relies_on=tuple(n for n, _ in left), defined_at=tuple(s for _, s in left))))
    return found


def proof_text(report: Report, whole: bool = True) -> str:
    """What is wrong with a function. Nothing if it is proved without assumptions. `whole`: with all goals, and not only the errors
    or the first one that is open.
    """
    at = f"{report.span.file}:{report.span.line}:{report.span.col}"
    lines: list[str] = []
    if report.verdict == "unsupported":
        lines.append(f"{at}: {report.function} is not verified: no support yet for {report.reason}")
    elif report.verdict == "contradictory":
        lines.append(f"{at}: {report.function} is contradictory: {report.reason}")
    said: set[tuple[Span, str]] = set()
    errors = [o for o in report.open if o.example is not None]
    shown = report.open if whole else errors or report.open[:1]
    more = len(report.open) - len(shown)
    for item in shown:
        goal, example = item.goal, item.example
        if example is not None and (goal.span, goal.text) in said:
            continue                                            # the same clause on another path
        said.add((goal.span, goal.text))
        lines.append(f"{goal.span.file}:{goal.span.line}:{goal.span.col}: {item.status} {report.function}/{item.name}: {goal.text}")
        if example is not None:
            lines += example_lines(report.function, example)
        if item.view is not None:
            lines += view_lines(report, item.view)
    if report.conditional:
        lines.append(f"{at}: the proofs of {_some(report.conditional)} use goals that are open")
    if report.unfinished is not None and any(o.goal.kind == "termination" for o in report.open):
        lines.append(f"{at}: {report.unfinished} did not end within {RUN_STEPS} steps")
    if report.fails is not None:
        lines.append(f"{at}: {report.function} relies on something that is not true, perhaps the contract of a function that it calls")
        lines.append(f"    {report.fails.call}: {report.fails.what}")
    elif report.tried and report.raised == report.tried and report.verdict in ("unproved", "unknown"):
        lines.append(f"{at}: all {report.tried} runs of {report.function} ended with an exception, so nothing is known about what it does otherwise")
    elif report.tried and report.verdict in ("unproved", "unknown"):
        ended = f", of which {report.raised} ended with an exception," if report.raised else ""
        lines.append(f"{at}: {report.tried} runs of {report.function}{ended} broke nothing; an invariant or a contract may be too weak"
                     "; `--suggest` looks for what is missing"
                     + ("" if whole else f", `--fn {report.function}` shows {f'{more} more, and ' if more else ''}what is known there"))
        if any(re.search(r"\b(forall|exists)\(", o.goal.text) for o in report.open):
            lines.append(f"{at}: a run tries only some values for `forall` and `exists`, so it can leave open whether they hold")
    if more and "`--fn" not in lines[-1]:
        lines.append(f"{at}: {more} more goal{'s are' if more > 1 else ' is'} open; `--fn {report.function}` shows {'them' if more > 1 else 'it'}")
    if report.verdict == "proved" and report.relies_on:
        lines.append(f"{at}: {report.function} is proved if these functions are: {', '.join(report.relies_on)}")
    lines += [f"{s.file}:{s.line}:{s.col}: {report.function} relies on this assumption" for s in report.assumed]
    return "".join(f"{line}\n" for line in lines)


def errors(report: Report) -> tuple[Open, ...]:
    """The open goals that are certainly wrong."""
    return tuple(o for o in report.open if o.example is not None and certain(report.function, o.example))


def fails(report: Report) -> bool:
    """Whether a call fails for another reason than an open goal of the function."""
    return report.fails is not None and certain(report.function, report.fails)


def certain(function: str, example: Counterexample) -> bool:
    """Whether a program can get there: calls lead to the object, if there is one, and the function is public. A private
    function can rely on what its callers do, and if they are wrong, their own runs show it.
    """
    return example.reached is not False and not is_private(function)


def example_lines(function: str, example: Counterexample) -> list[str]:
    lines = [f"    {example.call}: {example.what}"]
    if example.reached is False:
        lines.append("    no calls were found that lead to such an object; if it cannot exist, say so in an `@invariant`")
    elif is_private(function):
        lines.append(f"    `{function}` is private: if its callers exclude this, `requires` can say so")
    return lines


def view_lines(report: Report, view: View) -> list[str]:
    """The open parts of a goal, and what is known where it arises. A line number stands for one in the file of the function."""
    lines = [f"    open: {text}" for text in view.left]
    if view.left and len(view.left) < view.parts:
        lines.append(f"    the other {view.parts - len(view.left)} of {view.parts} parts are proved")
    if view.loops:
        where = f"line{'s' if len(view.loops) > 1 else ''} {', '.join(map(str, view.loops))}"
        lines.append(f"    the loop in {where} is not proved to keep it in every round, so nothing is known about it after the loop")
    if not view.facts:
        return lines
    lines.append("    known here:")
    for fact in view.facts:
        where = str(fact.span.line) if fact.span.file == report.span.file else f"{fact.span.file}:{fact.span.line}"
        text = {"if": "", "else": "not: ", "requires": "requires ", "invariant": "invariant "}.get(fact.kind, "") + " ".join(fact.text.split())
        notes = [*(["`old`: before this call"] if fact.kind == "call" and "old(" in text else []), *(["on some paths"] if fact.sometimes else []), *([f"open itself, {fact.open}"] if fact.open else [])]
        lines.append(f"      {where}: {text}" + (f"   ({'; '.join(notes)})" if notes else ""))
    if view.more:
        lines.append(f"      and {view.more} facts that have less to do with it")
    return lines


def _some(names: Sequence[str], most: int = 4) -> str:
    return ", ".join(names[:most]) + (f" and {len(names) - most} more goals" if len(names) > most else "")


def advice_text(path: Path, report: Report, advice: Advice) -> str:
    lines = [f"{path}:{c.line}:1: add to {'this loop' if c.in_loop else c.function}: {c.clause}" for c in advice.clauses]
    goals = "goal is" if len(advice.left) == 1 else "goals are"
    lines.append(f"    the checker proves {'this' if len(lines) == 1 else 'these'}"
                 + (f", and with {'it' if len(lines) == 1 else 'them'} {report.function}" if not advice.left else f"; {len(advice.left)} {goals} still open"))
    return "".join(f"{line}\n" for line in lines)


def trust_text(report: Report, others: Sequence[Report]) -> str:
    users = [r.function for r in others if report.function in r.trusts]
    used = f"; {', '.join(users)} rel{'ies' if len(users) == 1 else 'y'} on it" if users else ""
    return f"{report.span.file}:{report.span.line}:{report.span.col}: {report.function} is trusted, not proved{used}"


def proof_records(path: Path, report: Report) -> Iterator[dict[str, object]]:
    name = f"{path.stem}.{report.function}"
    yield {"schema": "sibon.verdict/1", "function": name, "verdict": report.verdict, "goals": report.goals,
           "open": len(report.open), "reason": report.reason or None, "relies_on": report.relies_on, "part_of": report.part_of,
           "trusts": report.trusts, "tried": report.tried, "raised": report.raised, "unfinished": report.unfinished,
           "fails": asdict(report.fails) if report.fails is not None else None,
           "assumptions": [asdict(s) for s in report.assumed],
           "bare": report.bare, "ran": report.ran, "escapes": report.escapes, "conditional": report.conditional, "inferred": [{"line": line, "clause": clause} for line, clause in report.inferred]}
    for item in report.open:
        yield {"schema": "sibon.goal/1", "id": f"{name}/{item.name}", "kind": item.goal.kind, "status": item.status,
               "span": asdict(item.goal.span), "clause": item.goal.text,
               "counterexample": asdict(item.example) if item.example is not None else None,
               "view": asdict(item.view) if item.view is not None else None}


def cmd_test(args: argparse.Namespace) -> int:
    diags: list[Diagnostic] = []
    outcomes: list[tuple[Path, str, Outcome]] = []
    for path, src in modules(args.paths):
        found = check(src)
        diags += found
        if not found:
            outcomes += [(path, name, outcome) for name, outcome in run_contracts(src, args.fn, args.run_trusted).items()]
    missing = set(args.fn or ()) - {name for _, name, _ in outcomes}
    if missing and not diags:
        print(f"no such function: {', '.join(sorted(missing))}", file=sys.stderr)
        return 2
    if diags:
        print(to_json_lines(diags) if args.json else "\n".join(d.render() for d in diags))
    if args.json:
        for path, name, outcome in outcomes:
            print(json.dumps(test_record(path, name, outcome), ensure_ascii=False))
    else:
        print(failures_text([(n, o) for _, n, o in outcomes], bool(args.fn)), end="")
        print(runs_text([(n, o) for _, n, o in outcomes], bool(args.fn)), end="", file=sys.stderr)
    if not args.json and not any(o.failures for _, _, o in outcomes):
        print(loose_text([(n, o) for _, n, o in outcomes if args.fn or o.promises and not is_private(n)]), end="")
    return int(bool(diags) or any(o.failures or o.runs is None for _, _, o in outcomes))


def loose_text(outcomes: Sequence[tuple[str, Outcome]]) -> str:
    """Other outcomes that contracts allow. They say nothing about the code, so failures come first."""
    found = [(name, o.span, o.loose) for name, o in outcomes if o.loose is not None and o.span is not None]
    lines = [f"{at.file}:{at.line}:{at.col}: the contract of {name} allows another outcome\n    {loose.call}: {loose.what}"
             for name, at, loose in found[:MOST_LOOSE]]
    if len(found) > MOST_LOOSE:
        lines.append(f"other contracts that allow another outcome: {', '.join(name for name, _, _ in found[MOST_LOOSE:])}; `--fn NAME` shows it")
    return "".join(f"{line}\n" for line in lines)


def failures_text(outcomes: Sequence[tuple[str, Outcome]], whole: bool) -> str:
    """What calls lead to comes first. An object that no calls were found for says little as long as there are such errors."""
    found = [(name, claim, example) for name, o in outcomes for claim, example in o.failures]
    wrong = [f for f in found if certain(f[0], f[2])]
    first = {name: (name, claim, example) for name, claim, example in reversed(found)}      # one of each function
    shown = found if whole else wrong or [first[name] for name, _ in outcomes if name in first][:MOST_DOUBTFUL]
    lines: list[str] = []
    for function, claim, example in shown:
        lines.append(f"{claim.span.file}:{claim.span.line}:{claim.span.col}: {claim.kind}{': ' if claim.text else ''}{claim.text}")
        lines += example_lines(function, example)
    hidden = dict.fromkeys(name for name, claim, example in found if (name, claim, example) not in shown)
    if hidden:
        lines.append(f"{'fix these errors first; ' if wrong else ''}`--fn NAME` shows more, which no calls of public functions were found for: {', '.join(hidden)}")
    return "".join(f"{line}\n" for line in lines)


def runs_text(outcomes: Sequence[tuple[str, Outcome]], whole: bool) -> str:
    """The runs of each function if something is special about them, and how many the others had together."""
    usual = [] if whole else [o for _, o in outcomes if o.runs and o.raised < o.runs and o.unfinished is None and not o.unreached and o.uncompared is None]
    lines = [f"{name}: {summary(outcome)}" for name, outcome in outcomes if not any(outcome is o for o in usual)]
    if usual:
        lines.append(f"{len(usual)} {'other ' if lines else ''}function{'s' if len(usual) > 1 else ''}: {sum(o.runs or 0 for o in usual)} runs")
    return "".join(f"{line}\n" for line in lines)


def summary(outcome: Outcome) -> str:
    if not outcome.runs and outcome.reason is not None:
        return outcome.reason
    parts = [f"{outcome.runs} runs{f', {outcome.raised} raised' if outcome.raised else ''}"]
    if outcome.raised and outcome.raised == outcome.runs:
        parts.append("no run returned, so nothing is known about what it does then")
    if outcome.unfinished is not None:
        parts.append(f"{outcome.unfinished} did not end")
    if outcome.unreached:
        parts.append(f"no run reached line{'s' if len(outcome.unreached) > 1 else ''} {', '.join(map(str, outcome.unreached))}")
    if outcome.reason is not None:
        parts.append(outcome.reason)
    if outcome.uncompared is not None:
        parts.append(f"no search for other outcomes that the contract allows: {outcome.uncompared}")
    return "; ".join(parts)


def test_record(path: Path, name: str, outcome: Outcome) -> dict[str, object]:
    return {"schema": "sibon.test/1", "function": f"{path.stem}.{name}", "runs": outcome.runs, "raised": outcome.raised,
            "unfinished": outcome.unfinished, "unreached": outcome.unreached, "ensures": outcome.promises, "compared": outcome.compared, "uncompared": outcome.uncompared,
            "loose": asdict(outcome.loose) if outcome.loose is not None else None,
            "reason": outcome.reason, "failures": [{"kind": c.kind, "span": asdict(c.span), "clause": c.text or None, **asdict(e)}
                                                   for c, e in outcome.failures]}


def fix_text(src: SourceFile, syntax_only: bool = False) -> tuple[str, list[str]]:
    """Apply autofixes one at a time, re-checking after each, until none applies."""
    text = src.text
    applied: list[str] = []
    for _ in range(MAX_FIX_ROUNDS):
        current = SourceFile(src.path, text)
        candidates = [d for d in check(current, syntax_only) if d.fix is not None and d.span.file == src.path]
        if not candidates:
            break
        diag = candidates[0]
        assert diag.fix is not None
        new_text = fixes.apply_edits(text, diag.fix.edits)
        if new_text == text or not fixes.parses(new_text):
            break
        applied.append(f"{diag.span.line}:{diag.span.col} {diag.code} {diag.fix.description}")
        text = new_text
    return text, applied


def cmd_fix(args: argparse.Namespace) -> int:
    changed = 0
    for path, src in modules(args.paths):
        new_text, applied = fix_text(src)
        if new_text == src.text:
            continue
        changed += 1
        if args.diff:
            sys.stdout.writelines(difflib.unified_diff(
                src.text.splitlines(keepends=True), new_text.splitlines(keepends=True),
                fromfile=str(path), tofile=str(path)))
        else:
            path.write_text(new_text, encoding="utf-8")
            for line in applied:
                print(f"{path}:{line}")
    if not args.diff:
        print(f"fixed {changed} file{'s' if changed != 1 else ''}", file=sys.stderr)
    return 0


def cmd_rules(args: argparse.Namespace) -> int:
    if args.markdown:
        print(rules_markdown())
        return 0
    codes = args.codes or list(RULES)
    unknown = [c for c in codes if c not in RULES]
    if unknown:
        print(f"unknown rule code: {', '.join(unknown)}", file=sys.stderr)
        return 2
    if args.json:
        for code in codes:
            r = RULES[code]
            print(json.dumps({"code": r.code, "category": r.category, "title": r.title,
                              "rewrite": r.rewrite, "autofix": r.autofix, "stage": r.stage}))
        return 0
    for code in codes:
        r = RULES[code]
        print(f"{r.code} [{r.category}] {r.title}\n    rewrite: {r.rewrite}")
    return 0


def cmd_contracts(args: argparse.Namespace) -> int:
    """Exit code 1: something is different from the revision, or a file has mistakes."""
    now = dict(modules(args.paths))
    diags = [d for src in now.values() for d in check(src)]
    if diags:
        print(to_json_lines(diags) if args.json else "\n".join(d.render() for d in dict.fromkeys(diags)))
        return 1
    named = {p.resolve() for p in now}
    for file in dict.fromkeys(file for src in now.values() for file in imported(src)):
        if Path(file).resolve() not in named:                      # a contract can use what the module imports
            now[Path(file)] = load(Path(file))
    old: dict[Path, SourceFile] = {}
    if args.against is not None:
        gone = [p for raw in args.paths if Path(raw).is_dir() for p in outline.removed(Path(raw), args.against)]
        for path in dict.fromkeys([*now, *(p for p, _ in iter_files(args.paths)), *gone]):       # also files that are no longer modules
            before = SourceFile(str(path), outline.at_revision(path, args.against) or "")
            if before.edition is not None and fixes.parses(before.text):
                old[path] = before
    known = {p: effects(src) for p, src in now.items()}
    earlier = {p: effects(src) if not check(src) else None for p, src in old.items()}
    known |= {p: {} for p, found in earlier.items() if found is None}           # not comparable
    texts, old_texts = ({p: made.of(src, found.get(p)) for p, src in sources.items()} for sources, found in ((now, known), (old, earlier))
                        for made in (outline.Outlines(sources.values()),))
    if args.against is not None:
        texts = {p: outline.difference(old_texts.get(p, ""), texts.get(p, ""), p, args.against) for p in dict.fromkeys([*now, *old])}
    for path, text in texts.items():
        if args.json:
            print(json.dumps({"schema": "sibon.contracts/1", "file": str(path), "against": args.against, "text": text}, ensure_ascii=False))
        else:
            print(f"# --- {path}\n{text}" if len(texts) > 1 and args.against is None else text, end="")
    return int(args.against is not None and any(texts.values()))


def cmd_skill(_: argparse.Namespace) -> int:
    print(resources.files("sibon").joinpath("skill.md").read_text(encoding="utf-8"), end="")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="sibon", description="Checker for the Sibon language (edition 2027).")
    parser.add_argument("--version", action="version", version=f"sibon {metadata.version('sibon')}")
    sub = parser.add_subparsers(dest="command", required=True)

    checking = sub.add_parser("check", help="check the language rules, and prove the contracts")
    checking.add_argument("paths", nargs="+")
    checking.add_argument("--json", action="store_true", help="one JSON object per finding, and a last one with the result")
    checking.add_argument("--fast", action="store_true", help="only syntax, types and ownership, without proofs")
    checking.add_argument("--syntax-only", action="store_true", help="run only the syntax stage")
    checking.add_argument("--fn", action="append", metavar="NAME", help="prove only this function")
    checking.add_argument("--suggest", action="store_true", help="look for clauses that are missing in functions without a proof")
    checking.add_argument("--no-cache", action="store_true", help="ask the solver again, also what it answered in earlier runs")
    checking.set_defaults(run=cmd_check)

    testing = sub.add_parser("test", help="run functions on small arguments and check their contracts")
    testing.add_argument("paths", nargs="+")
    testing.add_argument("--json", action="store_true", help="one JSON object per function (schema sibon.test/1)")
    testing.add_argument("--fn", action="append", metavar="NAME", help="test only this function")
    testing.add_argument("--run-trusted", action="store_true",
                         help="also run the bodies of trusted functions, which can do anything that Python can do")
    testing.set_defaults(run=cmd_test)

    fix = sub.add_parser("fix", help="apply the mechanical rewrites")
    fix.add_argument("paths", nargs="+")
    fix.add_argument("--diff", action="store_true", help="print a diff instead of writing files")
    fix.set_defaults(run=cmd_fix)

    rules = sub.add_parser("rules", help="describe rule codes")
    rules.add_argument("codes", nargs="*")
    rules.add_argument("--markdown", action="store_true", help="the rule table used in the skill file")
    rules.add_argument("--json", action="store_true")
    rules.set_defaults(run=cmd_rules)

    contracts = sub.add_parser("contracts", help="print what a person has to read: everything but the bodies that are proved")
    contracts.add_argument("paths", nargs="+")
    contracts.add_argument("--against", metavar="REVISION", help="print what is different from a git revision, and exit with 1 if anything is")
    contracts.add_argument("--json", action="store_true", help="one JSON object per file (schema sibon.contracts/1)")
    contracts.set_defaults(run=cmd_contracts)

    skill = sub.add_parser("skill", help="print the guide for coding agents")
    skill.set_defaults(run=cmd_skill)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(argv)
    except SystemExit as exit_:
        return 2 if exit_.code not in (0, None) else 0
    try:
        with deep_recursion():                                      # also to look for constants, and to print
            code: int = args.run(args)
    except (Unreadable, NothingToDo, SolverMissing, outline.NoRevision) as error:
        print(error, file=sys.stderr)
        return 2
    return code


if __name__ == "__main__":
    raise SystemExit(main())
