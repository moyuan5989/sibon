"""Contracts as Python functions: run a function in CPython and report everything its contract says that is not true."""
from __future__ import annotations

import ast
import copy
import dataclasses
import random
import types
import typing
from collections.abc import Callable, Mapping
from typing import Any

import annotated_types

from adder.tool.types.symbols import contract_block, is_spec_block

type Node = ast.FunctionDef


class Skipped(Exception):
    """The arguments do not satisfy the precondition."""


class _Runtime(ast.NodeTransformer):
    """`implies` as an operator, and `old(e)` as a call of a function of the arguments at entry."""

    def __init__(self, params: list[str]) -> None:
        self.params = params

    def visit_Call(self, node: ast.Call) -> ast.expr:
        self.generic_visit(node)
        if isinstance(node.func, ast.Name) and node.func.id == "implies":
            return ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), node.args[0]), node.args[1]])
        if isinstance(node.func, ast.Name) and node.func.id == "old":
            before = ast.Starred(ast.Name("__before", ast.Load()), ast.Load())
            return ast.Call(_function(self.params, node.args[0]), [before], [])
        return node


def _function(params: list[str], body: ast.expr) -> ast.Lambda:
    return ast.Lambda(ast.arguments([], [ast.arg(p) for p in params], None, [], [], None, []), body)


class Contract:
    """The contract of one function of a module that has been executed in `namespace`."""

    def __init__(self, node: Node, namespace: dict[str, Any], owner: type | None = None) -> None:
        self.function: Callable[..., Any] = getattr(owner, node.name) if owner else namespace[node.name]
        self.namespace = namespace
        positional = [a.arg for a in node.args.posonlyargs + node.args.args]
        self.by_name = [a.arg for a in node.args.kwonlyargs]
        self.params = positional + self.by_name
        self.hints: Mapping[str, Any] = typing.get_type_hints(self.function, namespace, include_extras=True)
        if owner is not None:
            self.hints = {"self": owner, **self.hints}
        block = contract_block(node)
        calls = [s.value for s in block.body if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)] if block else []
        named = [(c.func.id, c) for c in calls if isinstance(c.func, ast.Name)]
        self.requires = [self._compile(c.args[0]) for n, c in named if n == "requires"]
        self.ensures = [(ast.unparse(c.args[0]), self._predicate(c.args[0])) for n, c in named if n == "ensures"]
        self.raises = [(namespace.get(ast.unparse(c.args[0])) or getattr(__builtins__, ast.unparse(c.args[0]), None)
                        or eval(ast.unparse(c.args[0]), namespace),
                        self._compile(c.args[1]) if len(c.args) > 1 else None,
                        self._predicate(c.keywords[0].value) if c.keywords else None) for n, c in named if n == "raises"]

    def _compile(self, expr: ast.expr, *extra: str) -> Callable[..., Any]:
        body = _Runtime(self.params).visit(copy.deepcopy(expr))
        whole = ast.Expression(_function(["__before", *self.params, *extra], body))
        return eval(compile(ast.fix_missing_locations(whole), "<contract>", "eval"), self.namespace)

    def _predicate(self, expr: ast.expr) -> Callable[..., Any]:
        if isinstance(expr, ast.Lambda):
            args = expr.args.posonlyargs + expr.args.args
            return self._compile(expr.body, args[0].arg)
        return self._compile(expr, "__unused")

    def violation(self, args: list[Any]) -> str | None:
        """Call the function, and return what is wrong. Raises `Skipped` for arguments that are not allowed."""
        before = copy.deepcopy(args)
        if not all(conforms(a, self.hints[p]) for p, a in zip(self.params, args, strict=True)):
            raise Skipped
        for condition in self.requires:
            if not condition(before, *before):
                raise Skipped
        expected = [(cls, condition(before, *before) if condition else None, then) for cls, condition, then in self.raises]
        try:
            count = len(args) - len(self.by_name)
            result = self.function(*args[:count], **dict(zip(self.by_name, args[count:], strict=True)))
        except (MemoryError, OverflowError, RecursionError):
            raise
        except Exception as error:
            allowed = [then for cls, holds, then in expected if type(error) is cls and holds is not False]
            if not allowed:
                return f"raises {error!r}"
            if not all(then is None or then(before, *args, error) for then in allowed):
                return f"raises {error!r}, but `then` does not hold"
            return self._changed(args)
        if any(holds for _, holds, _ in expected):
            return f"returns {result!r} instead of raising"
        if not conforms(result, self.hints["return"]):
            return f"returns {result!r}, which is not of the type"
        for text, holds in self.ensures:
            if not holds(before, *args, result):
                return f"returns {result!r}, but {text} does not hold"
        return self._changed(args)

    def _changed(self, args: list[Any]) -> str | None:
        wrong = [p for p, a in zip(self.params, args, strict=True) if not conforms(a, self.hints[p])]
        return f"leaves an invalid value in {wrong}" if wrong else None


def proof_blocks_removed(tree: ast.Module) -> ast.Module:
    """The tree without specification blocks, which need names that a mutation may have removed."""
    class Remove(ast.NodeTransformer):
        def visit_If(self, node: ast.If) -> ast.stmt:
            self.generic_visit(node)
            return ast.copy_location(ast.Pass(), node) if is_spec_block(node) else node
    return ast.fix_missing_locations(Remove().visit(copy.deepcopy(tree)))


# --- annotations -------------------------------------------------------------------------------------------

def _resolved(hint: Any) -> Any:
    while isinstance(hint, typing.TypeAliasType):
        hint = hint.__value__
    origin = typing.get_origin(hint)
    if isinstance(origin, typing.TypeAliasType):                    # Mut[T] and Own[T]
        return _resolved(typing.get_args(hint)[0])
    return hint


def _parts(hint: Any) -> tuple[Any, tuple[Any, ...]]:
    return typing.get_origin(hint), typing.get_args(hint)


def _items(value: Any, cls: type) -> list[Any] | None:
    return list(value) if type(value) is cls else None


def conforms(value: Any, hint: Any) -> bool:
    hint = _resolved(hint)
    if hint is None or hint is type(None):
        return value is None
    origin, args = _parts(hint)
    if origin is typing.Annotated:
        return conforms(value, args[0]) and all(_holds(value, bound) for bound in args[1:])
    if origin in (typing.Union, types.UnionType):
        return any(conforms(value, a) for a in args)
    if origin in (list, tuple):
        items = _items(value, origin)
        if items is None:
            return False
        if origin is list or (len(args) == 2 and args[1] is ...):
            return all(conforms(x, args[0]) for x in items)
        return len(items) == len(args) and all(map(conforms, items, args))
    if dataclasses.is_dataclass(hint):
        hints = typing.get_type_hints(hint, include_extras=True)
        return type(value) is hint and all(conforms(getattr(value, f.name), hints[f.name]) for f in dataclasses.fields(hint))
    return type(value) is hint


def _holds(value: Any, bound: Any) -> bool:
    match bound:
        case annotated_types.Ge(ge=limit):
            return value >= limit
        case annotated_types.Gt(gt=limit):
            return value > limit
        case annotated_types.Le(le=limit):
            return value <= limit
        case annotated_types.Lt(lt=limit):
            return value < limit
        case annotated_types.MinLen(min_length=limit):
            return len(value) >= limit
        case annotated_types.MaxLen(max_length=limit):
            return len(value) <= limit
        case _:
            return True


def random_value(hint: Any, rng: random.Random, numbers: tuple[int, ...] = ()) -> Any:
    """A small value of a type. `numbers` are constants of the program, where its behaviour may change."""
    hint = _resolved(hint)
    if hint is None or hint is type(None):
        return None
    origin, args = _parts(hint)
    if origin is typing.Annotated:
        tries = [random_value(args[0], rng, numbers) for _ in range(20)]
        return next((v for v in tries if conforms(v, hint)), tries[0])
    if origin in (typing.Union, types.UnionType):
        return random_value(rng.choice(args), rng, numbers)
    size = rng.choice((0, 1, 1, 2, 2, 3, 4))
    if origin is list or (origin is tuple and len(args) == 2 and args[1] is ...):
        items = [random_value(args[0], rng, numbers) for _ in range(size)]
        if args[0] is int and rng.random() < 0.4:
            items.sort()
        return items if origin is list else tuple(items)
    if origin is tuple:
        return tuple(random_value(a, rng, numbers) for a in args)
    if dataclasses.is_dataclass(hint) and isinstance(hint, type):
        hints = typing.get_type_hints(hint, include_extras=True)
        return hint(*(random_value(hints[f.name], rng, numbers) for f in dataclasses.fields(hint)))
    if hint is int:
        near = rng.choice(numbers) + rng.randrange(-1, 2) if numbers and rng.random() < 0.15 else rng.randrange(-3, 6)
        return near if abs(near) < 10_000 else rng.randrange(-3, 6)
    if hint is bool:
        return rng.random() < 0.5
    assert hint is str, hint
    return "".join(rng.choice("ab0 é") for _ in range(size))
