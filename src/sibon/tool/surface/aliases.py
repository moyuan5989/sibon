"""Generic type aliases: `Pair[int]` becomes what `type Pair[T] = tuple[T, T]` says, before anything reads the types."""
from __future__ import annotations

import ast
import copy
from typing import cast


def expand(tree: ast.Module) -> None:
    """Write out the uses of generic aliases. A use that does not fit its alias stays, and is reported with the other types."""
    aliases = {s.name.id: s for s in tree.body if isinstance(s, ast.TypeAlias) and s.type_params}
    if not aliases:
        return
    types = _Types(aliases)
    for node in ast.walk(tree):                                 # elsewhere, the name can be a variable
        match node:
            case ast.TypeAlias(name=ast.Name(id=name)):
                types.open = [name]
                node.value = types.of(node.value)
                types.open = []
            case ast.arg(annotation=ast.expr() as annotation):
                node.annotation = types.of(annotation)
            case ast.AnnAssign():
                node.annotation = types.of(node.annotation)
            case ast.FunctionDef(returns=ast.expr() as result) | ast.AsyncFunctionDef(returns=ast.expr() as result):
                node.returns = types.of(result)
            case ast.Call(func=ast.Name(id="forall" | "exists"), args=[kind, _]):
                node.args[0] = types.of(kind)
            case _:
                pass


class _Types(ast.NodeTransformer):
    def __init__(self, aliases: dict[str, ast.TypeAlias]) -> None:
        self.aliases = aliases
        self.open: list[str] = []

    def of(self, annotation: ast.expr) -> ast.expr:
        return cast(ast.expr, self.visit(annotation))

    def visit_Subscript(self, node: ast.Subscript) -> ast.expr:
        self.generic_visit(node)
        alias = self.aliases.get(node.value.id) if isinstance(node.value, ast.Name) else None
        if alias is None or alias.name.id in self.open:
            return node
        given = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
        names = [p.name for p in alias.type_params if isinstance(p, ast.TypeVar)]
        if not len(names) == len(alias.type_params) == len(given):
            return node
        self.open.append(alias.name.id)
        value = self.visit(copy.deepcopy(alias.value))          # its own uses first, so that the arguments are visited once
        self.open.pop()
        return cast(ast.expr, _Arguments(dict(zip(names, given, strict=True)), node).visit(value))


class _Arguments(ast.NodeTransformer):
    """Puts the arguments in, and the rest where the alias is used."""

    def __init__(self, given: dict[str, ast.expr], use: ast.expr) -> None:
        self.given = given
        self.use = use

    def visit(self, node: ast.AST) -> ast.AST:
        if isinstance(node, ast.Name) and node.id in self.given:
            return copy.deepcopy(self.given[node.id])
        if isinstance(node, ast.expr):
            ast.copy_location(node, self.use)
        return self.generic_visit(node)
