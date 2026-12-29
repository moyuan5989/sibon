"""A second look at the calls of a module: the rules for types must have read every argument.

An argument that a rule forgets would have no meaning for the later stages, and a proof could ignore what Python does with it.
"""
from __future__ import annotations

import ast
from collections.abc import Iterable, Iterator, Mapping

from sibon.tool.surface.blocks import FunctionNode
from sibon.tool.types.table import ITERATOR_FUNCTIONS, ITERATOR_METHODS
from sibon.tool.types.ty import Ty


def unread(functions: Iterable[FunctionNode], types: Mapping[ast.expr, Ty]) -> Iterator[ast.expr]:
    """The arguments without a type that are not one of the forms which have none."""
    for function in functions:
        variables = {n.arg for n in ast.walk(function) if isinstance(n, ast.arg)} \
            | {n.id for n in ast.walk(function) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        for call in (c for stmt in function.body for c in _calls(stmt)):      # `calls(bank.pay)` names a method
            if not (isinstance(call.func, ast.Name) and call.func.id in ("calls", "assert_never")):
                yield from (a for a in (*call.args, *(k.value for k in call.keywords)) if not _read(a, types, variables))


def _calls(node: ast.AST) -> Iterator[ast.Call]:
    """The calls in a statement, without those in annotations, such as `Ge(0)`."""
    if isinstance(node, ast.Call):
        yield node
    for name, value in ast.iter_fields(node):
        if name != "annotation":
            for part in value if isinstance(value, list) else [value]:
                if isinstance(part, ast.AST):
                    yield from _calls(part)


def _read(expr: ast.expr, types: Mapping[ast.expr, Ty], variables: set[str]) -> bool:
    if expr in types:
        return True
    match expr:
        case ast.Lambda(body=body):
            return _read(body, types, variables)
        case ast.GeneratorExp(elt=elt):
            return _read(elt, types, variables)
        case ast.Constant(value):
            return value is None or isinstance(value, bool)                 # `strict=True`, and the default of `pop`
        case ast.Name(name):
            return name not in variables                                    # a function or a class
        case ast.Attribute(value):
            return _read(value, types, variables)                           # a method, or a function of a capability
        case ast.Tuple(parts) | ast.BoolOp(_, parts):
            return all(_read(p, types, variables) for p in parts)
        case ast.UnaryOp(_, part):
            return _read(part, types, variables)
        case ast.Compare(left, _, rest):
            return all(_read(p, types, variables) for p in (left, *rest))
        case ast.Call(ast.Name(name)):
            return name in ITERATOR_FUNCTIONS or name == "isinstance"       # the walk comes to its arguments
        case ast.Call(ast.Attribute(value, name)):
            return name in ITERATOR_METHODS and _read(value, types, variables)
        case _:
            return False
