"""Private functions that return a part of an argument.

    def _shelf(self, n: int) -> list[Book]:
        return self.shelves.get(n, [])

A list in `self.shelves` has one owner, so a function cannot return it. But a private one is only seen in its module, and there a call
can stand for what the function returns: `books = self._shelf(n)` is `books = self.shelves.get(n, [])`, which is a view. The
function then needs no proof of its own. This works if every use is a call on a parameter such as `self`, or of a function, with names and
constants.
"""
from __future__ import annotations

import ast
import copy
from collections.abc import Iterator, Mapping

from sibon.tool.surface.blocks import body_after_docstring, is_private
from sibon.tool.types.symbols import Function, Module, decorator_names
from sibon.tool.types.ty import Choice, Record, is_value


def expand(module: Module) -> dict[str, tuple[str, ...]]:
    """Put what such functions return in the place of their calls. The result has the callers of each of them."""
    found: dict[str, tuple[str, ...]] = {}
    while True:
        functions = module.written
        new = {n: callers for n, fn in functions.items() if n not in found and _is_part(fn) and (callers := _callers(fn, functions))}
        if not new:
            return _inherited(found, functions) | found
        name = next(iter(new))                                      # one that another one uses can be a part only after it
        found[name] = new[name]
        for caller in new[name]:
            _Expand(functions[name], functions[caller]).visit(functions[caller].node)


def _inherited(found: Mapping[str, tuple[str, ...]], functions: Mapping[str, Function]) -> dict[str, tuple[str, ...]]:
    """A base and its subclasses have a copy of a method each. Perhaps only some of them use it."""
    def place(fn: Function) -> tuple[str, int, int]:
        return fn.name.rpartition(".")[2], fn.node.lineno, fn.node.col_offset

    used = {place(functions[name]): callers for name, callers in found.items()}
    return {n: used[place(fn)] for n, fn in functions.items()
            if n not in found and place(fn) in used and not any(any(_mentions(fn, caller)) for caller in functions.values())}


def _returned(fn: Function) -> ast.expr | None:
    match body_after_docstring(fn.node.body):
        case [ast.Return(ast.expr() as value)]:
            return value
        case _:
            return None


def _is_part(fn: Function) -> bool:
    if not is_private(fn.name) or fn.is_async or fn.types or fn.static or is_value(fn.result) or not fn.params or not fn.supported \
            or {*decorator_names(fn.node)} - {"property"} or any(p.mode not in ("ro", "copy") for p in fn.params):
        return False
    names = {p.name for p in fn.params}

    def is_index(expr: ast.expr) -> bool:
        return not isinstance(expr, ast.Call) and _is_simple(expr) and {n.id for n in ast.walk(expr) if isinstance(n, ast.Name)} <= names

    def is_path(expr: ast.expr) -> bool:
        return isinstance(expr, ast.Name) and expr.id in names or isinstance(expr, ast.Attribute) and is_path(expr.value)

    def is_place(expr: ast.expr) -> bool:
        match expr:
            case ast.Attribute(value):
                return is_place(value)
            case ast.Subscript(value, index):
                return is_place(value) and is_index(index)
            case _:
                return is_path(expr)

    match _returned(fn):
        case ast.Call(ast.Attribute(table, "get"), [key, *rest], []):
            return is_place(table) and is_index(key) and len(rest) < 2 and all(isinstance(r, (ast.List, ast.Dict, ast.Call)) for r in rest)
        case ast.Attribute() | ast.Subscript() as place:
            return is_place(place)
        case _:
            return False


def _callers(fn: Function, functions: Mapping[str, Function]) -> tuple[str, ...]:
    """The functions that use `fn`, if a call of it can be replaced in all of them."""
    found: list[str] = []
    for name, caller in functions.items():
        every = [*_mentions(fn, caller)]
        if every and (caller.name == fn.name or not all(_arguments(fn, caller, use) is not None for use in every)):
            return ()
        if every:
            found.append(name)
    return tuple(found)


def _mentions(fn: Function, caller: Function) -> Iterator[ast.expr]:
    """Where a function has the name of `fn`: the calls, and everything else."""
    owner, _, name = fn.name.rpartition(".")
    called = {id(n.func): n for n in ast.walk(caller.node) if isinstance(n, ast.Call)}
    for node in ast.walk(caller.node):
        if isinstance(node, ast.Attribute if owner else ast.Name) and (node.attr if isinstance(node, ast.Attribute) else node.id) == name:
            if isinstance(node, ast.Attribute) and _class_of(node.value, caller) not in (owner, None):
                continue                                            # the method of another class with this name
            yield called.get(id(node), node) if not fn.attribute else node


def _class_of(receiver: ast.expr, caller: Function) -> str | None:
    """The class of a parameter such as `self`, or of `old(self)`. For other objects it is not known here."""
    match receiver:
        case ast.Name(name) | ast.Call(ast.Name("old"), [ast.Name(name)]) if (own := name.removesuffix("%")) not in _bound(*caller.node.body):
            return next((p.ty.name for p in caller.params if p.name == own and isinstance(p.ty, (Record, Choice))), None)   # `self%` is its copy
        case _:
            return None


def _arguments(fn: Function, caller: Function, use: ast.expr) -> dict[str, ast.expr] | None:
    """What the parameters stand for in a call, or None if it cannot be replaced."""
    function, value = use.func if isinstance(use, ast.Call) else use, _returned(fn)
    names = [p.name for p in fn.params]
    if value is None or {n.id for n in (*ast.walk(value), function) if isinstance(n, ast.Name)} - {*names} & _bound(caller.node):
        return None                                                 # a name means something else in the caller
    given: list[ast.expr] = []
    if "." in fn.name:
        if not isinstance(function, ast.Attribute) or _class_of(function.value, caller) != fn.name.rpartition(".")[0]:
            return None
        given.append(function.value)
    elif not isinstance(function, ast.Name):
        return None
    named: dict[str, ast.expr] = {}
    if isinstance(use, ast.Call):
        given += use.args
        named = {k.arg: k.value for k in use.keywords if k.arg is not None}
        if len(named) != len(use.keywords):
            return None
    elif not fn.attribute:
        return None
    found = {**dict(zip(names, given, strict=False)), **named}
    return found if len(given) + len(named) == len(names) and found.keys() == {*names} and all(map(_is_simple, found.values())) else None


def _bound(*parts: ast.AST) -> set[str]:
    """Every name that gets a value there, in whichever scope."""
    nodes = [n for part in parts for n in ast.walk(part)]
    return {n.id for n in nodes if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load)} | {n.arg for n in nodes if isinstance(n, ast.arg)} \
        | {n.name for n in nodes if isinstance(n, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and n.name is not None}


def _is_simple(arg: ast.expr) -> bool:
    """Whether it does not matter when, and how often, an argument is evaluated."""
    match arg:
        case ast.Name() | ast.Constant() | ast.Call(ast.Name("old"), [ast.Name()]):
            return True
        case ast.Attribute(value) | ast.UnaryOp(_, value):
            return _is_simple(value)
        case ast.BinOp(left, ast.Add() | ast.Sub(), right):
            return _is_simple(left) and _is_simple(right)
        case ast.Tuple(elts):
            return all(map(_is_simple, elts))
        case _:
            return False


class _Expand(ast.NodeTransformer):
    def __init__(self, fn: Function, caller: Function) -> None:
        self.fn = fn
        self.caller = caller
        self.uses = {id(use) for use in _mentions(fn, caller)}

    def visit(self, node: ast.AST) -> ast.AST:
        if id(node) not in self.uses or not isinstance(node, ast.expr):
            return self.generic_visit(node)
        arguments, value = _arguments(self.fn, self.caller, node), _returned(self.fn)
        assert arguments is not None and value is not None
        made: ast.expr = _Replace(arguments).visit(copy.deepcopy(value))
        return made


class _Replace(ast.NodeTransformer):
    def __init__(self, arguments: Mapping[str, ast.expr]) -> None:
        self.arguments = arguments

    def visit_Name(self, node: ast.Name) -> ast.expr:
        return copy.deepcopy(self.arguments[node.id]) if node.id in self.arguments else node
