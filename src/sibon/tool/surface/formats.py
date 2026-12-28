"""Literal format specifications of f-string fields."""
from __future__ import annotations

import ast
import re
import sys

FIELDS = ("use a literal format spec with width, optional fill and `<`, `>` or `^` alignment. "
          "Integers also allow `+`, zero padding, grouping with `,` or `_` and `d x X o b`. Strings allow `.precision`")
_ALIGN = r"(?:.?[<>^])?"
_INTEGER = re.compile(_ALIGN + r"\+?([0-9]*)(?:[,_]?d?|_?[xXob])", re.DOTALL)
_TEXT = re.compile(_ALIGN + r"([0-9]*)(?:\.([0-9]+))?", re.DOTALL)


def literal(field: ast.FormattedValue) -> str | None:
    spec = field.format_spec
    if spec is None:
        return ""
    if isinstance(spec, ast.JoinedStr):
        if not spec.values:
            return ""
        if len(spec.values) == 1 and isinstance(spec.values[0], ast.Constant) and isinstance(spec.values[0].value, str):
            return spec.values[0].value
    return None


def width(spec: str, integer: bool) -> int | None:
    """The field width, or None for a spec outside the subset."""
    match = (_INTEGER if integer else _TEXT).fullmatch(spec)
    if match is None:
        return None
    for digits in match.groups():
        number = (digits or "").lstrip("0")
        if number and (len(number) > 19 or int(number) > sys.maxsize):
            return None
    return int(match[1].lstrip("0") or "0")
