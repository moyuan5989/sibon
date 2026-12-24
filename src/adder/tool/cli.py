"""`adder` command line.

Exit codes (design 10.2): 0 nothing to report, 1 diagnostics or something without a proof, 2 usage error,
3 only goals for which the solver ran out of resources. `check` says which stages ran.
"""
from __future__ import annotations

import argparse
import difflib
import json
import sys
from collections import Counter
from collections.abc import Iterator, Sequence
from dataclasses import asdict
from pathlib import Path

from adder.tool.diag import Diagnostic, to_json_lines
from adder.tool.rules import RULES, rules_markdown
from adder.tool.source import SourceFile
from adder.tool.stages import check, prove
from adder.tool.surface import fixes
from adder.tool.vc.module import MODULE
from adder.tool.vc.solver import SolverMissing
from adder.tool.vc.verify import Report

MAX_FIX_ROUNDS = 200


def iter_files(paths: Sequence[str]) -> Iterator[tuple[Path, bool]]:
    """Yield (file, named_explicitly). Directories are searched for .py files."""
    for raw in paths:
        path = Path(raw)
        if path.is_dir():
            for file in sorted(path.rglob("*.py")):
                if not any(part.startswith(".") for part in file.parts):
                    yield file, False
        else:
            yield path, True


class Unreadable(Exception):
    """A file that cannot be read as UTF-8 text."""


def load(path: Path) -> SourceFile:
    try:
        return SourceFile(str(path), path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError) as error:
        raise Unreadable(f"{path}: {error}") from None


def cmd_check(args: argparse.Namespace) -> int:
    if args.level == "L3" and args.syntax_only:
        print("--syntax-only and --level L3 exclude each other", file=sys.stderr)
        return 2
    all_diags: list[Diagnostic] = []
    reports: list[tuple[Path, Report]] = []
    checked = 0
    for path, explicit in iter_files(args.paths):
        src = load(path)
        if src.edition is None:
            if explicit and not args.json:
                print(f"{path}: not an Adder module (no `# adder: 2027` first line); skipped", file=sys.stderr)
            continue
        checked += 1
        diags = check(src, args.syntax_only)
        all_diags.extend(diags)
        if args.level == "L3" and not diags:
            reports += [(path, r) for r in prove(src, args.fn) if r.function != MODULE or r.verdict != "proved"]
    missing = set(args.fn or ()) - {r.function for _, r in reports}
    if args.level == "L3" and missing and not all_diags:
        print(f"no such function: {', '.join(sorted(missing))}", file=sys.stderr)
        return 2
    if args.json:
        if all_diags:
            print(to_json_lines(all_diags))
        for path, report in reports:
            for record in proof_records(path, report):
                print(json.dumps(record, ensure_ascii=False))
    else:
        for diag in all_diags:
            print(diag.render())
        for _, report in reports:
            print(proof_text(report), end="")
        files = "file" if checked == 1 else "files"
        summary = f"{len(all_diags)} diagnostic{'s' if len(all_diags) != 1 else ''} in {checked} {files}"
        if args.level == "L3":
            counts = Counter(r.verdict for _, r in reports)
            print(f"{summary}; functions: {', '.join(f'{n} {v}' for v, n in counts.items()) or 'none'}", file=sys.stderr)
        else:
            skipped = "types, ownership and proofs" if args.syntax_only else "contracts and proofs"
            print(f"{summary} ({skipped} not checked)", file=sys.stderr)
    verdicts = {r.verdict for _, r in reports} - {"proved"}
    return 1 if all_diags or verdicts - {"unknown"} else 3 if verdicts else 0


def proof_text(report: Report) -> str:
    """What is wrong with a function. Nothing if it is proved without assumptions."""
    at = f"{report.span.file}:{report.span.line}:{report.span.col}"
    lines: list[str] = []
    if report.verdict == "unsupported":
        lines.append(f"{at}: {report.function} is not verified: no support yet for {report.reason}")
    elif report.verdict == "contradictory":
        lines.append(f"{at}: the preconditions of {report.function} exclude every argument")
    for name, goal, answer in report.open:
        lines.append(f"{goal.span.file}:{goal.span.line}:{goal.span.col}: {answer} {report.function}/{name}: {goal.text}")
    if report.verdict == "proved" and report.relies_on:
        lines.append(f"{at}: {report.function} is proved if these functions are: {', '.join(report.relies_on)}")
    lines += [f"{s.file}:{s.line}:{s.col}: {report.function} relies on this assumption" for s in report.assumed]
    return "".join(f"{line}\n" for line in lines)


def proof_records(path: Path, report: Report) -> Iterator[dict[str, object]]:
    name = f"{path.stem}.{report.function}"
    yield {"schema": "adder.verdict/1", "function": name, "verdict": report.verdict, "goals": report.goals,
           "open": len(report.open), "reason": report.reason or None, "relies_on": report.relies_on,
           "assumptions": [asdict(s) for s in report.assumed]}
    for goal_name, goal, answer in report.open:
        yield {"schema": "adder.goal/1", "id": f"{name}/{goal_name}", "kind": goal.kind, "status": answer,
               "span": asdict(goal.span), "clause": goal.text}


def fix_text(src: SourceFile, syntax_only: bool = False) -> tuple[str, list[str]]:
    """Apply autofixes one at a time, re-checking after each, until none applies."""
    text = src.text
    applied: list[str] = []
    for _ in range(MAX_FIX_ROUNDS):
        current = SourceFile(src.path, text)
        candidates = [d for d in check(current, syntax_only) if d.fix is not None]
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
    for path, _ in iter_files(args.paths):
        src = load(path)
        if src.edition is None:
            continue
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
            print(json.dumps({"code": r.code, "category": r.category, "design": r.design, "title": r.title,
                              "rewrite": r.rewrite, "autofix": r.autofix, "stage": r.stage}))
        return 0
    for code in codes:
        r = RULES[code]
        print(f"{r.code} [{r.category}] {r.title}\n    rewrite: {r.rewrite}\n    design: {r.design}")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="adder", description="Checker for the Adder language (edition 2027).")
    sub = parser.add_subparsers(dest="command", required=True)

    checking = sub.add_parser("check", help="report diagnostics")
    checking.add_argument("paths", nargs="+")
    checking.add_argument("--json", action="store_true", help="one JSON object per diagnostic (schema adder.diag/1)")
    checking.add_argument("--syntax-only", action="store_true", help="run only the syntax stage")
    checking.add_argument("--level", choices=("L0", "L3"), default="L0", help="L3 also proves the contracts")
    checking.add_argument("--fn", action="append", metavar="NAME", help="with L3: verify only this function")
    checking.set_defaults(run=cmd_check)

    fix = sub.add_parser("fix", help="apply the mechanical rewrites")
    fix.add_argument("paths", nargs="+")
    fix.add_argument("--diff", action="store_true", help="print a diff instead of writing files")
    fix.set_defaults(run=cmd_fix)

    rules = sub.add_parser("rules", help="describe rule codes")
    rules.add_argument("codes", nargs="*")
    rules.add_argument("--markdown", action="store_true", help="the rule table used in the skill file")
    rules.add_argument("--json", action="store_true")
    rules.set_defaults(run=cmd_rules)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(argv)
    except SystemExit as exit_:
        return 2 if exit_.code not in (0, None) else 0
    try:
        code: int = args.run(args)
    except (Unreadable, SolverMissing) as error:
        print(error, file=sys.stderr)
        return 2
    return code


if __name__ == "__main__":
    raise SystemExit(main())
