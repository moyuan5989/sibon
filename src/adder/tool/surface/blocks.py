"""Parsing, and the `if SPEC:` blocks of the parsed file."""
from __future__ import annotations

import ast
from collections.abc import Iterable, Sequence
from typing import TypeGuard

from adder.tool.source import SourceFile
from adder.tool.surface.names import CONTRACT_CLAUSES, LOOP_CLAUSES

type FunctionNode = ast.FunctionDef | ast.AsyncFunctionDef
type LoopNode = ast.For | ast.While

_COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


def parse(src: SourceFile) -> ast.Module:
    """The file, in which no block has both clauses and proof steps.

    The first block of a function or a loop can go on with proof steps after its clauses. They become a block of their
    own, so that everything that reads the tree sees one form.
    """
    tree = ast.parse(src.text, filename=src.path, feature_version=(3, 15))
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            _split(node.body, 1 if has_docstring(node.body) else 0, CONTRACT_CLAUSES)
        elif isinstance(node, (ast.For, ast.While)):
            _split(node.body, 0, LOOP_CLAUSES)
    return src.assemble(tree)


def _split(body: list[ast.stmt], at: int, clauses: frozenset[str]) -> None:
    first = body[at] if at < len(body) else None
    if first is None or not is_spec_block(first) or first.orelse:
        return
    count = next((i for i, s in enumerate(first.body) if not is_clause(s, clauses)), len(first.body))
    if 0 < count < len(first.body):
        steps = first.body[count:]
        rest = ast.copy_location(ast.If(ast.copy_location(ast.Name("SPEC", ast.Load()), first.test), steps, []), steps[0])
        rest.end_lineno, rest.end_col_offset = first.end_lineno, first.end_col_offset
        del first.body[count:]
        first.end_lineno, first.end_col_offset = first.body[-1].end_lineno, first.body[-1].end_col_offset
        body.insert(at + 1, rest)


def is_clause(stmt: ast.stmt, names: frozenset[str]) -> bool:
    return isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name) \
        and stmt.value.func.id in names


def is_spec_block(stmt: ast.stmt) -> TypeGuard[ast.If]:
    return isinstance(stmt, ast.If) and isinstance(stmt.test, ast.Name) and stmt.test.id == "SPEC"


def has_docstring(body: Sequence[ast.stmt]) -> bool:
    return bool(body) and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) \
        and isinstance(body[0].value.value, str)


def body_after_docstring(body: list[ast.stmt]) -> list[ast.stmt]:
    return body[1:] if has_docstring(body) else body


def contract_block(node: FunctionNode) -> ast.If | None:
    return _with_clauses(body_after_docstring(node.body), CONTRACT_CLAUSES)


def loop_block(node: LoopNode) -> ast.If | None:
    return _with_clauses(node.body, LOOP_CLAUSES)


def _with_clauses(body: Sequence[ast.stmt], clauses: frozenset[str]) -> ast.If | None:
    first = body[0] if body else None
    return first if first is not None and is_spec_block(first) and is_clause(first.body[0], clauses) else None


def bound_names(stmts: Iterable[ast.stmt]) -> frozenset[str]:
    """Names assigned by the statements, not counting comprehension variables."""
    found: set[str] = set()

    def visit(node: ast.AST) -> None:
        if isinstance(node, _COMPREHENSIONS):
            targets = {id(n) for g in node.generators for n in ast.walk(g.target)}
            for child in ast.walk(node):
                if isinstance(child, ast.Name) and isinstance(child.ctx, ast.Store) and id(child) not in targets:
                    found.add(child.id)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            found.add(node.id)
        elif isinstance(node, (ast.ExceptHandler, ast.MatchAs)) and node.name is not None:
            found.add(node.name)
        for child in ast.iter_child_nodes(node):
            visit(child)

    for stmt in stmts:
        visit(stmt)
    return frozenset(found - {"_"})
