"""Names for expressions in the clauses of a contract or a loop.

    if SPEC:
        paid = [o for o in orders if o.paid]
        ensures(lambda r: r == sum(o.total for o in paid))

Such a name stands for its expression, in the state that the clause speaks about. The tree gets the expression in the
place of every use, so no later stage knows about definitions.
"""
from __future__ import annotations

import ast
from collections.abc import Sequence
from copy import deepcopy
from dataclasses import dataclass
from typing import cast

from adder.tool.surface.names import BUILTIN_NAMES

COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


@dataclass(frozen=True, slots=True)
class Problem:
    node: ast.AST
    message: str


@dataclass(frozen=True, slots=True)
class Definition:
    stmt: ast.Assign
    name: str
    inside: ast.AST                             # the function
    block: ast.If


def definition_of(stmt: ast.stmt) -> str | None:
    """The name, if a statement can be a definition."""
    match stmt:
        case ast.Assign([ast.Name(name)]) if name != "_":
            return name
        case _:
            return None


def _bound_by(node: ast.AST) -> list[str]:
    """The variables that a comprehension or a lambda has of its own."""
    if isinstance(node, COMPREHENSIONS):
        return [n.id for g in node.generators for n in ast.walk(g.target) if isinstance(n, ast.Name)]
    if isinstance(node, ast.Lambda):
        return [a.arg for a in (*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs)]
    return []


def _free(node: ast.AST, bound: frozenset[str] = frozenset()) -> set[str]:
    """The names that an expression takes from where it stands."""
    if isinstance(node, ast.Name):
        return {node.id} - bound
    outside = _free(node.generators[0].iter, bound) if isinstance(node, COMPREHENSIONS) else set[str]()
    inside = bound | {*_bound_by(node)}
    return outside.union(*(_free(child, inside) for child in ast.iter_child_nodes(node)))


class _Expand(ast.NodeTransformer):
    """Puts the expression in the place of a name."""

    def __init__(self, name: str, value: ast.expr) -> None:
        self.name = name
        self.value = value
        self.free = _free(value)
        self.bound: list[str] = []
        self.uses = 0
        self.captured: list[tuple[ast.Name, str]] = []

    def visit_Name(self, node: ast.Name) -> ast.expr:
        if node.id != self.name or not isinstance(node.ctx, ast.Load) or node.id in self.bound:
            return node
        self.uses += 1
        self.captured += [(node, n) for n in self.bound if n in self.free][:1]
        return deepcopy(self.value)

    def visit(self, node: ast.AST) -> ast.AST:
        first = node.generators[0] if isinstance(node, COMPREHENSIONS) else None
        source = first.iter if first is not None else None
        if first is not None and source is not None:            # it is evaluated outside of the comprehension
            source, first.iter = cast(ast.expr, self.visit(source)), ast.Constant(None)
        new = _bound_by(node)
        self.bound += new
        result: ast.AST = super().visit(node)
        del self.bound[len(self.bound) - len(new):]
        if first is not None and source is not None:
            first.iter = source
        return result


def expand(block: ast.If, function: ast.AST, found: list[Definition], problems: list[Problem]) -> None:
    """Take the definitions out of a block, and put what they stand for into the statements below them."""
    left: list[ast.stmt] = []
    waiting = [*block.body]
    while waiting:
        stmt = waiting.pop(0)
        name = definition_of(stmt)
        if name is None or not isinstance(stmt, ast.Assign):
            left.append(stmt)
            continue
        found.append(Definition(stmt, name, function, block))
        expansion = _Expand(name, stmt.value)
        for s in waiting:
            expansion.visit(s)                  # it changes statements in place
        if not expansion.uses:
            problems.append(Problem(stmt, f"no clause below uses `{name}`"))
        problems += [Problem(use, f"`{name}` mentions `{other}`, which is another variable here; rename one of them")
                     for use, other in expansion.captured]
    block.body = left


def check_names(tree: ast.Module, found: Sequence[Definition], problems: list[Problem]) -> None:
    """A definition is a local variable for CPython, so nothing else in the function can use its name."""
    outside = {n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}
    outside |= {n.id for s in tree.body if isinstance(s, (ast.Assign, ast.AnnAssign)) for n in ast.walk(s) if isinstance(n, ast.Name)}
    outside |= {a.asname or a.name for s in tree.body if isinstance(s, (ast.Import, ast.ImportFrom)) for a in s.names}
    names = {id(d.inside): {n.id if isinstance(n, ast.Name) else n.arg for n in ast.walk(d.inside) if isinstance(n, (ast.Name, ast.arg))}
             for d in found}
    seen: set[tuple[int, str]] = set()
    for each in found:
        if each.name in names[id(each.inside)] or each.name in outside | BUILTIN_NAMES or (id(each.block), each.name) in seen:
            problems.append(Problem(each.stmt, f"`{each.name}` is used above this line, or means something else in this function or module"))
        seen.add((id(each.block), each.name))
