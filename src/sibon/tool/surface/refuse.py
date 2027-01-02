"""Errors that Python raises by itself in the methods of a model, as `raise` statements.

    def leave(self, player: int) -> None:       def leave(self, player: int) -> None:
        del self.scores[player]                     if player not in self.scores:
                                                        raise KeyError(player)
                                                    del self.scores[player]

This is done for operations on fields and parameters which happen each time their statement runs. The order of the errors has to stay the same, so a
statement is only looked at up to the first part that could fail in another way or that changes something.
"""
from __future__ import annotations

import ast
import copy
from collections.abc import Callable, Collection, Mapping, Sequence

from sibon.tool.surface.blocks import is_spec_block

_MAPS = "dict", "Mapping"
_ROWS = {"list": "list", "deque": "deque", "Sequence": "sequence", "tuple": "tuple", "str": "string"}
_BUILTIN = frozenset({*_ROWS, *_MAPS, "set", "frozenset"})
_READS = frozenset({"get", "copy", "count", "keys", "values", "items", "startswith", "endswith", "isdisjoint", "issubset", "issuperset"})


def _args(kind: ast.expr | None) -> list[ast.expr]:
    if not isinstance(kind, ast.Subscript):
        return []
    return kind.slice.elts if isinstance(kind.slice, ast.Tuple) else [kind.slice]


def _head(kind: ast.expr | None) -> str:
    match kind:
        case ast.Subscript(ast.Name(name)) | ast.Name(name):
            return name
        case _:
            return ""


class Refusals:
    """`known`: the annotations of parameters and fields, such as `self.scores`. `classes`: those of the fields of data classes. `changing`: the names
    of `heappop` and the like. `wanted`: the exceptions to look for, or None for all."""

    def __init__(self, known: Mapping[str, ast.expr | None], classes: Mapping[str, Mapping[str, ast.expr]], changing: Mapping[str, str],
                 wanted: Collection[str] | None) -> None:
        self.known = known
        self.classes = classes
        self.changing = changing
        self.wanted = wanted
        self.found: list[ast.stmt] = []

    # --- types ------------------------------------------------------------------------------------------------

    def _kind(self, expr: ast.expr) -> ast.expr | None:
        """The annotation that a value would have, as far as the text shows it."""
        match expr:
            case ast.Constant(int() | str() as value):
                return ast.Name("str" if isinstance(value, str) else "int")
            case ast.Name(name):
                return self.known.get(name)
            case ast.Attribute(ast.Name(itself), name) if f"{itself}.{name}" in self.known:
                return self.known[f"{itself}.{name}"]
            case ast.Attribute(value, name):
                return self.classes.get(_head(self._kind(value)), {}).get(name)
            case ast.Subscript(value, ast.Slice()):
                return self._kind(value)
            case ast.Subscript(value, key):
                kind = self._kind(value)
                args = _args(kind)
                if _head(kind) == "str":
                    return kind
                if _head(kind) in _MAPS and len(args) == 2:
                    return args[1]
                if self._is_fixed(kind):
                    return args[key.value] if isinstance(key, ast.Constant) and isinstance(key.value, int) and 0 <= key.value < len(args) else None
                return args[0] if _head(kind) in _ROWS and args else None
            case ast.BinOp(left, ast.Add() | ast.Sub() | ast.Mult(), right):
                kinds = {_head(self._kind(left)), _head(self._kind(right))}
                return ast.Name("int") if kinds == {"int"} else ast.Name("str") if kinds == {"str"} and isinstance(expr.op, ast.Add) else None
            case ast.UnaryOp(ast.USub(), value) if _head(self._kind(value)) == "int":
                return ast.Name("int")
            case ast.Call(ast.Name("len")):
                return ast.Name("int")
            case _:
                return None

    @staticmethod
    def _is_fixed(kind: ast.expr | None) -> bool:
        """`tuple[int, str]`"""
        args = _args(kind)
        return _head(kind) == "tuple" and not (len(args) == 2 and isinstance(args[1], ast.Constant) and args[1].value is ...)

    def _is_plain(self, *values: ast.expr) -> bool:
        """Whether operators on the values are those of Python, which cannot fail."""
        return all(_head(self._kind(v)) in ("int", "str", "bool") for v in values)

    # --- what can fail ----------------------------------------------------------------------------------------

    def _refuse(self, test: ast.expr, error: str, given: ast.expr, place: ast.expr) -> bool:
        if self.wanted is not None and error not in self.wanted:
            return False
        made = ast.If(test, [ast.Raise(ast.Call(ast.Name(error, ast.Load()), [given], []), None)], [])
        for node in ast.walk(made):
            if isinstance(node, (ast.expr, ast.stmt)) and not hasattr(node, "lineno"):
                ast.copy_location(node, place)
        self.found.append(made)
        return True

    def _missing(self, values: ast.expr, key: ast.expr, error: str, given: ast.expr, place: ast.expr) -> bool:
        test = ast.Compare(copy.deepcopy(key), [ast.NotIn()], [copy.deepcopy(values)])
        return self._refuse(test, error, copy.deepcopy(given), place)

    def _empty(self, values: ast.expr, text: str, place: ast.expr) -> bool:
        length = ast.Call(ast.Name("len", ast.Load()), [copy.deepcopy(values)], [])
        return self._refuse(ast.Compare(length, [ast.Eq()], [ast.Constant(0)]), "IndexError", ast.Constant(text), place)

    def _index(self, values: ast.expr, key: ast.expr, place: ast.expr, text: str = "index out of range") -> bool:
        """`values[key]`, or a method that takes a key or an index."""
        kind = self._kind(values)
        if _head(kind) in _MAPS:
            return self._missing(values, key, "KeyError", key, place)
        if _head(kind) not in _ROWS or _head(self._kind(key)) != "int":
            return False
        if self._is_fixed(kind):
            return self._kind(ast.Subscript(values, key)) is not None
        length = ast.Call(ast.Name("len", ast.Load()), [copy.deepcopy(values)], [])
        low = ast.Compare(copy.deepcopy(key), [ast.Lt()], [ast.UnaryOp(ast.USub(), length)])
        high = ast.Compare(copy.deepcopy(key), [ast.GtE()], [copy.deepcopy(length)])
        return self._refuse(ast.BoolOp(ast.Or(), [low, high]), "IndexError", ast.Constant(f"{_ROWS[_head(kind)]} {text}"), place)

    def _all(self, parts: Sequence[ast.expr | None]) -> bool:
        return all(self._visit(p) for p in parts if p is not None)

    def _visit(self, expr: ast.expr) -> bool:
        """Note what an expression refuses. False: it can fail in another way or change something, so nothing after it counts."""
        match expr:
            case ast.Constant() | ast.Name():
                return True
            case ast.Attribute(ast.Name(itself), name) if f"{itself}.{name}" in self.known:
                return True
            case ast.Attribute(value):
                return self._visit(value) and self._kind(expr) is not None         # and not a property
            case ast.Tuple(parts) | ast.List(parts) | ast.Set(parts):
                return self._all(parts)
            case ast.Starred(value):
                return self._visit(value) and _head(self._kind(value)) in _BUILTIN
            case ast.Dict(keys, values):
                return self._all([p for pair in zip(keys, values, strict=True) for p in pair])
            case ast.BinOp(left, op, right):
                return self._all([left, right]) and isinstance(op, (ast.Add, ast.Sub, ast.Mult)) and self._is_plain(left, right)
            case ast.UnaryOp(_, value):
                return self._visit(value) and self._is_plain(value)
            case ast.Compare(left, ops, [right, *more]):
                fine = self._is_plain(left, right) or isinstance(ops[0], (ast.In, ast.NotIn)) and self._is_plain(left) and _head(self._kind(right)) != ""
                return self._all([left, right]) and fine and not more
            case ast.BoolOp(_, [first, *_]) | ast.IfExp(first):
                self._visit(first)
                return False
            case ast.Subscript(value, ast.Slice(low, high)):
                return self._all([value, low, high]) and _head(self._kind(value)) in _ROWS
            case ast.Subscript(value, key):
                return self._all([value, key]) and self._index(value, key, expr)
            case ast.Call(ast.Attribute(value, method), args, []):
                return self._all([value, *args]) and self._method(value, method, args, expr)
            case ast.Call(ast.Name("len"), [value]):
                return self._visit(value) and _head(self._kind(value)) in _BUILTIN
            case ast.Call(ast.Name(name), args, keywords):
                if self._all([*args, *(k.value for k in keywords)]) and self.changing.get(name) == "heappop" and _head(self._kind(args[0])) == "list":
                    self._empty(args[0], "index out of range", expr)
                return False
            case _:
                return False

    def _method(self, value: ast.expr, method: str, args: Sequence[ast.expr], place: ast.expr) -> bool:
        head = _head(self._kind(value))
        match method, args:
            case ("__delitem__", [key]):
                self._index(value, key, place, "assignment index out of range")
            case ("pop", [key]):
                self._index(value, key, place) if head in _MAPS else self._index(value, key, place, "pop index out of range")
            case ("pop" | "popleft", []) if head in ("list", "deque"):
                self._empty(value, "pop from an empty deque" if head == "deque" else "pop from empty list", place)
            case ("remove", [x]) if head == "set":
                self._missing(value, x, "KeyError", x, place)
            case ("remove", [x]) if head in ("list", "deque"):
                self._missing(value, x, "ValueError", ast.Constant(f"{head}.remove(x): x not in {head}"), place)
            case ("index", [x]) if head in ("list", "deque", "tuple"):
                return self._missing(value, x, "ValueError", ast.Constant(f"{head}.index(x): x not in {head}"), place)
            case _:
                return method in _READS and head in _BUILTIN
        return False

    # --- statements -------------------------------------------------------------------------------------------

    def _statement(self, stmt: ast.stmt) -> None:
        match stmt:
            case ast.Expr(value) | ast.Return(ast.expr() as value) | ast.If(value) | ast.For(iter=value) | ast.Match(value):
                self._visit(value)
            case ast.Assign([target], value) | ast.AnnAssign(target=target, value=ast.expr() as value):
                if self._visit(value) and isinstance(target, ast.Subscript) and not isinstance(target.slice, ast.Slice) \
                        and self._all([target.value, target.slice]) and _head(self._kind(target.value)) in ("list", "deque"):
                    self._index(target.value, target.slice, target, "assignment index out of range")
            case ast.AugAssign(ast.Subscript(row, key) as target, _, value) if not isinstance(key, ast.Slice):
                if self._all([row, key]) and self._index(row, key, target):
                    self._visit(value)
            case ast.AugAssign(ast.Name() | ast.Attribute(ast.Name()), _, value):
                self._visit(value)
            case _:
                pass

    def block(self, stmts: Sequence[ast.stmt], changed: bool, after: Callable[[ast.stmt, bool], bool]) -> list[ast.stmt]:
        """The statements with those that raise. After a change of the object there are none: a model refuses before it.

        `after`: whether the object can have changed after a statement, and before the statements in it if it is a loop.
        """
        made: list[ast.stmt] = []
        for stmt in stmts:
            if is_spec_block(stmt) or isinstance(stmt, (ast.Try, ast.TryStar)):
                made.append(stmt)
                changed = after(stmt, changed)
                continue
            if not changed:
                self.found = []
                self._statement(stmt)
                made += self.found
            later = after(stmt, changed)
            match stmt:
                case ast.If(test):
                    inside = after(ast.Expr(test), changed)
                    stmt.body = self.block(stmt.body, inside, after)
                    stmt.orelse = self.block(stmt.orelse, inside, after)
                case ast.For() | ast.While():
                    stmt.body = self.block(stmt.body, later, after)
                case ast.Match(subject, cases):
                    for case in cases:
                        case.body = self.block(case.body, after(ast.Expr(subject), changed), after)
                case _:
                    pass
            made.append(stmt)
            changed = later
        return made
