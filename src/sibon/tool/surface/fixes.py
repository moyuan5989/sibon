"""Building and applying source edits for autofixes.

Every fix is a list of non-overlapping edits on the original text. `apply` checks that the result
still parses; a fix that would not parse is dropped rather than applied.
"""
from __future__ import annotations

import ast
import re

from sibon.tool.diag import Edit
from sibon.tool.source import SourceFile


def apply_edits(text: str, edits: tuple[Edit, ...]) -> str:
    ordered = sorted(edits, key=lambda e: (e.start, e.end))
    for a, b in zip(ordered, ordered[1:]):
        if b.start < a.end:
            raise ValueError("overlapping edits")
    out: list[str] = []
    pos = 0
    for edit in ordered:
        out.append(text[pos:edit.start])
        out.append(edit.text)
        pos = edit.end
    out.append(text[pos:])
    return "".join(out)


def parses(text: str) -> bool:
    try:
        ast.parse(text)
    except SyntaxError:
        return False
    return True


def ensure_import(src: SourceFile, tree: ast.Module, module: str, name: str) -> list[Edit]:
    """Edits that make `from module import name` available at module level."""
    existing: ast.ImportFrom | None = None
    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom) and stmt.module == module and stmt.level == 0:
            if any(alias.name == name and alias.asname is None for alias in stmt.names):
                return []
            existing = stmt
    if existing is not None:
        start, end = src.node_range(existing)
        segment = src.text[start:end]
        if "#" in segment:                              # a comment can be in front of the parenthesis
            first = src.node_range(existing.names[0])[0]
            return [Edit(first, first, f"{name}, ")]
        if segment.rstrip().endswith(")"):
            close = start + segment.rstrip().rfind(")")
            before = src.text[start:close].rstrip()
            cut = start + len(before)
            sep = " " if before.endswith(",") else ", "
            return [Edit(cut, cut, f"{sep}{name}")]
        return [Edit(end, end, f", {name}")]
    anchor_line = 1                                     # after the edition marker
    for index, stmt in enumerate(tree.body):
        if module != "__future__" and isinstance(stmt, (ast.Import, ast.ImportFrom)):
            anchor_line = stmt.end_lineno or stmt.lineno
        elif index == 0 and isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
            anchor_line = stmt.end_lineno or stmt.lineno
            if module == "__future__" and len(tree.body) > 1 and tree.body[1].lineno == anchor_line:
                end = src.node_range(stmt)[1]
                return [Edit(end, end, f"; from {module} import {name}")]
    offset = src.line_starts[min(anchor_line, len(src.lines))]
    line = f"from {module} import {name}\n"
    if offset > 0 and not src.text[:offset].endswith("\n"):
        line = "\n" + line
    return [Edit(offset, offset, line)]


_IS_NOT = re.compile(r"\bis\s+not\b")
_IS = re.compile(r"\bis\b")


def operator_gap_edit(src: SourceFile, left: ast.expr, right: ast.expr, mapping: dict[str, str]) -> Edit | None:
    """Rewrite the comparison operator between two operands, leaving the operands untouched."""
    start = src.node_range(left)[1]
    end = src.node_range(right)[0]
    gap = src.text[start:end]
    new = gap
    if "is not" in mapping and _IS_NOT.search(gap):
        new = _IS_NOT.sub(mapping["is not"], gap, count=1)
    elif "is" in mapping and _IS.search(gap):
        new = _IS.sub(mapping["is"], gap, count=1)
    elif "!=" in mapping and "!=" in gap:
        new = gap.replace("!=", mapping["!="], 1)
    elif "==" in mapping and "==" in gap:
        new = gap.replace("==", mapping["=="], 1)
    if new == gap:
        return None
    return Edit(start, end, new)
