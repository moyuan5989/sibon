"""Diagnostics. The structured form is the API (design 10.3); the text form is a rendering of it."""
from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any

from adder.tool.rules import RULES
from adder.tool.source import Span

SCHEMA = "adder.diag/1"


@dataclass(frozen=True, slots=True)
class Edit:
    """Replace text[start:end] with `text`. Offsets are character offsets into the file."""

    start: int
    end: int
    text: str


@dataclass(frozen=True, slots=True)
class Fix:
    description: str
    edits: tuple[Edit, ...]


@dataclass(frozen=True, slots=True)
class Diagnostic:
    code: str
    span: Span
    message: str
    fix: Fix | None = None

    @property
    def category(self) -> str:
        return RULES[self.code].category

    def to_json(self) -> dict[str, Any]:
        rule = RULES[self.code]
        out: dict[str, Any] = {
            "schema": SCHEMA,
            "code": self.code,
            "category": rule.category,
            "rule": rule.title,
            "design": rule.design,
            "span": {
                "file": self.span.file,
                "line": self.span.line,
                "col": self.span.col,
                "end_line": self.span.end_line,
                "end_col": self.span.end_col,
            },
            "message": self.message,
            "rewrite": rule.rewrite,
            "autofix": None,
        }
        if self.fix is not None:
            out["autofix"] = {
                "description": self.fix.description,
                "edits": [{"start": e.start, "end": e.end, "text": e.text} for e in self.fix.edits],
            }
        return out

    def render(self) -> str:
        rule = RULES[self.code]
        head = f"{self.span.file}:{self.span.line}:{self.span.col}: {self.code} {self.message}"
        lines = [head]
        if rule.rewrite:
            lines.append(f"    rewrite: {rule.rewrite}")
        if self.fix is not None:
            lines.append(f"    autofix: {self.fix.description} (adder fix)")
        lines.append(f"    design: {rule.design}")
        return "\n".join(lines)


def to_json_lines(diags: list[Diagnostic]) -> str:
    return "\n".join(json.dumps(d.to_json(), ensure_ascii=False) for d in diags)
