"""The checker's stages in order. A stage runs only on files that the earlier ones accept."""
from __future__ import annotations

import ast
import sys
from collections.abc import Collection, Generator
from contextlib import contextmanager

from adder.tool.bir.borrow import check_borrows
from adder.tool.bir.lower import lower_module
from adder.tool.diag import Diagnostic
from adder.tool.replay.triage import Outcome, Task, recursive_callees, refute, search_all
from adder.tool.source import SourceFile, Span
from adder.tool.surface.subset import check_source
from adder.tool.types.check import check_types
from adder.tool.vc.verify import Report, verify


# Enough for an expression with thousands of operands; the default of 1000 is not.
RECURSION_LIMIT = 50_000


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
    except RecursionError, MemoryError:             # the parser raises MemoryError for the same reason
        return [Diagnostic("X003", Span(src.path, 1, 1, 1, 1), "the code is nested too deeply to check")]


def _check(src: SourceFile, syntax_only: bool) -> list[Diagnostic]:
    diagnostics = check_source(src)
    if diagnostics or syntax_only:
        return diagnostics
    typed = check_types(src, ast.parse(src.text, filename=src.path))
    if typed.diagnostics:
        return list(typed.diagnostics)
    return check_borrows(src, lower_module(src, typed).values())[0]


def prove(src: SourceFile, only: Collection[str] | None = None) -> list[Report]:
    """Verify the functions of a file in which `check` finds nothing, and look for counterexamples to what is not proved."""
    with deep_recursion():
        typed = check_types(src, ast.parse(src.text, filename=src.path))
        return refute(src, typed, verify(src, typed, only))


def run_contracts(src: SourceFile, only: Collection[str] | None = None, run_trusted: bool = False) -> dict[str, Outcome]:
    """Run the functions of a file in which `check` finds nothing, and compare what they do with their contracts.

    A trusted function can do anything on this machine. Without `run_trusted`, its contract answers for it.
    """
    with deep_recursion():
        typed = check_types(src, ast.parse(src.text, filename=src.path))
        functions = {n: fn for n, fn in typed.module.functions.items() if only is None or n in only}
        names = [n for n, fn in functions.items() if run_trusted or not fn.trusted]
        outcomes = search_all(src, [Task(n, recursive_callees(typed, n), run_trusted=run_trusted) for n in names])
    skipped = Outcome({}, (), 0, reason="trusted and not run; `--run-trusted` runs it")
    return dict.fromkeys(functions, skipped) | dict(zip(names, outcomes, strict=True))
