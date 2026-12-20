"""`adder` command line.

Exit codes (design 10.2): 0 nothing to report, 1 diagnostics, 2 usage error.
Only the syntax-level stage of L0 exists so far; `check` says which stages ran.
"""
from __future__ import annotations

import argparse
import difflib
import json
import sys
from collections.abc import Iterator, Sequence
from pathlib import Path

from adder.tool.diag import Diagnostic, to_json_lines
from adder.tool.rules import RULES, rules_markdown
from adder.tool.source import SourceFile
from adder.tool.surface import fixes
from adder.tool.surface.subset import check_source

STAGES_RUN = ("syntax",)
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


def load(path: Path) -> SourceFile:
    return SourceFile(str(path), path.read_text(encoding="utf-8"))


def cmd_check(args: argparse.Namespace) -> int:
    all_diags: list[Diagnostic] = []
    checked = 0
    for path, explicit in iter_files(args.paths):
        src = load(path)
        if src.edition is None:
            if explicit and not args.json:
                print(f"{path}: not an Adder module (no `# adder: 2027` first line); skipped", file=sys.stderr)
            continue
        checked += 1
        all_diags.extend(check_source(src))
    if args.json:
        if all_diags:
            print(to_json_lines(all_diags))
    else:
        for diag in all_diags:
            print(diag.render())
        files = "file" if checked == 1 else "files"
        summary = f"{len(all_diags)} diagnostic{'s' if len(all_diags) != 1 else ''} in {checked} {files}"
        print(f"{summary} (stages run: {', '.join(STAGES_RUN)}; types, ownership and proofs are not checked yet)",
              file=sys.stderr)
    return 1 if all_diags else 0


def fix_text(src: SourceFile) -> tuple[str, list[str]]:
    """Apply autofixes one at a time, re-checking after each, until none applies."""
    text = src.text
    applied: list[str] = []
    for _ in range(MAX_FIX_ROUNDS):
        current = SourceFile(src.path, text)
        candidates = [d for d in check_source(current) if d.fix is not None]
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

    check = sub.add_parser("check", help="report diagnostics")
    check.add_argument("paths", nargs="+")
    check.add_argument("--json", action="store_true", help="one JSON object per diagnostic (schema adder.diag/1)")
    check.add_argument("--syntax-only", action="store_true",
                       help="run only the syntax-level stage (currently the only stage)")
    check.set_defaults(run=cmd_check)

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
    code: int = args.run(args)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
