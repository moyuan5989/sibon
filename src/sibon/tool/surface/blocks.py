"""Parsing, and the `if SPEC:` blocks of the parsed file."""
from __future__ import annotations

import ast
from collections.abc import Iterable, Sequence
from typing import TypeGuard

from sibon.tool.source import SourceFile
from sibon.tool.surface.definitions import Definition, Problem, check_names, definition_of, expand
from sibon.tool.surface.names import CONTRACT_CLAUSES, LOOP_CLAUSES

type FunctionNode = ast.FunctionDef | ast.AsyncFunctionDef
type LoopNode = ast.For | ast.While

_COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


def parse(src: SourceFile) -> ast.Module:
    """The file, in which no block has both clauses and proof steps, and no clause uses a name for an expression.

    The first block of a function or a loop can go on with proof steps after its clauses. They become a block of their
    own, so that everything that reads the tree sees one form. `del d[k]` becomes the call that Python makes.
    """
    tree = parse_and_check(src)[0]
    _Deletions().visit(tree)
    return tree


class _Deletions(ast.NodeTransformer):
    def visit_Delete(self, node: ast.Delete) -> list[ast.stmt]:
        found: list[ast.stmt] = []
        for target in node.targets:
            if isinstance(target, ast.Subscript):
                method = ast.copy_location(ast.Attribute(target.value, "__delitem__", ast.Load()), target)
                call = ast.copy_location(ast.Call(method, [target.slice], []), target)
                found.append(ast.copy_location(ast.Expr(call), node))
        return found


def parse_and_check(src: SourceFile) -> tuple[ast.Module, list[Problem]]:
    """The same, and what is wrong with the names for expressions."""
    tree = ast.parse(src.text, filename=src.path)
    found: list[Definition] = []
    problems: list[Problem] = []
    for function in [n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]:
        _split(function.body, 1 if has_docstring(function.body) else 0, CONTRACT_CLAUSES, function, found, problems)
        for loop in [n for n in ast.walk(function) if isinstance(n, (ast.For, ast.While))]:
            _split(loop.body, 0, LOOP_CLAUSES, function, found, problems)
    check_names(tree, found, problems)
    return src.assemble(tree), problems


def _split(body: list[ast.stmt], at: int, clauses: frozenset[str], function: ast.AST, found: list[Definition], problems: list[Problem]) -> None:
    first = body[at] if at < len(body) else None
    if first is None or not is_spec_block(first) or first.orelse:
        return
    count = 0
    for i, stmt in enumerate(first.body):
        if is_clause(stmt, clauses):
            count = i + 1
        elif definition_of(stmt) is None:
            break
    if count == 0:
        return
    end = first.body[count - 1]
    steps = len(first.body) - count
    if any(not is_clause(s, clauses) for s in first.body[:count]):
        kept = first.body[count:]
        first.body = first.body[:count]
        first.body.append(ast.If(first.test, kept, []))         # a proof step can use the names too
        expand(first, function, found, problems)
        rest = first.body.pop()
        assert isinstance(rest, ast.If)
        first.body += rest.body
        count = len(first.body) - steps
    if steps:
        proof = first.body[count:]
        block = ast.copy_location(ast.If(ast.copy_location(ast.Name("SPEC", ast.Load()), first.test), proof, []), proof[0])
        block.end_lineno, block.end_col_offset = first.end_lineno, first.end_col_offset
        del first.body[count:]
        first.end_lineno, first.end_col_offset = end.end_lineno, end.end_col_offset
        body.insert(at + 1, block)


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
