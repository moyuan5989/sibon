"""The checker's stages in order. A stage runs only on files that the earlier ones accept."""
from __future__ import annotations

import ast

from adder.tool.diag import Diagnostic
from adder.tool.source import SourceFile
from adder.tool.surface.subset import check_source
from adder.tool.types.check import check_types


def check(src: SourceFile, syntax_only: bool = False) -> list[Diagnostic]:
    diagnostics = check_source(src)
    if diagnostics or syntax_only:
        return diagnostics
    return list(check_types(src, ast.parse(src.text, filename=src.path)).diagnostics)
