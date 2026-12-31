"""Classes with an `__init__` of their own, as data classes with a function that makes their objects.

`__init__` becomes a static method that returns the object. Its fields are local variables until all of them have a value, and
then the object is made, so it is never seen before it is complete:

    def __init__(self, limit: int) -> None:         @staticmethod
        self.limit = limit                          def __init__(limit: int) -> Cart:
                                                        self.limit: int
                                                        self.limit = limit
                                                        return Cart.%new(self.limit)

`self.limit` is the name of the variable, and `%new` that of the constructor: no program can use such names.
"""
from __future__ import annotations

import ast
import copy
from collections.abc import Iterator, Sequence
from typing import cast

NEW = "%new"
_FUNCTIONS = ast.FunctionDef, ast.AsyncFunctionDef
_COMPREHENSIONS = ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp
_SCOPES = (*_FUNCTIONS, ast.Lambda, *_COMPREHENSIONS)

type Problem = tuple[ast.AST, str]


def init_of(node: ast.ClassDef) -> ast.FunctionDef | None:
    """The `__init__` of a class that is neither a data class nor has a base."""
    if node.bases or any(not (isinstance(d, ast.Call) and isinstance(d.func, ast.Name) and d.func.id == "implements") for d in node.decorator_list):
        return None
    return next((m for m in node.body if isinstance(m, ast.FunctionDef) and m.name == "__init__"), None)


def _receiver(init: ast.FunctionDef) -> str | None:
    first = next(iter(init.args.posonlyargs + init.args.args), None)
    return first.arg if first is not None and first.annotation is None and len(init.args.posonlyargs + init.args.args) > len(init.args.defaults) else None


def _declared(node: ast.ClassDef) -> dict[str, ast.expr]:
    """`limit: int` in the body of the class says what type a field has."""
    return {s.target.id: s.annotation for s in node.body if isinstance(s, ast.AnnAssign) and s.value is None and isinstance(s.target, ast.Name)}


def _is_field(node: ast.AST, itself: str) -> bool:
    return isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == itself


def _stores(init: ast.FunctionDef, itself: str) -> list[tuple[str, ast.Attribute]]:
    """The fields that `__init__` assigns, in the order of the text."""
    found = [n for n in ast.walk(init) if isinstance(n, ast.Attribute) and isinstance(n.ctx, ast.Store) and _is_field(n, itself)]
    return [(n.attr, n) for n in sorted(found, key=lambda n: (n.lineno, n.col_offset))]


def _types(node: ast.ClassDef, init: ast.FunctionDef, itself: str) -> dict[str, ast.expr | None]:
    """The annotations of the fields. None: the type does not follow from the text."""
    found: dict[str, ast.expr | None] = {**_declared(node), **dict.fromkeys(n for n, _ in _stores(init, itself) if n not in _declared(node))}
    params = {a.arg: a.annotation for a in (*init.args.posonlyargs, *init.args.args, *init.args.kwonlyargs)}
    for stmt in (s for s in ast.walk(init) if isinstance(s, ast.AnnAssign) and _is_field(s.target, itself)):
        name = cast(ast.Attribute, stmt.target).attr
        found[name] = found[name] or stmt.annotation
    for assigned in (s for s in ast.walk(init) if isinstance(s, ast.Assign) and _is_field(s.targets[0], itself)):
        name = cast(ast.Attribute, assigned.targets[0]).attr
        found[name] = found[name] or _type_of(assigned.value, {**params, **{f"{itself}.{n}": t for n, t in found.items()}})
    return found


def _one(types: Sequence[ast.expr | None]) -> ast.expr | None:
    """The type that all of some have."""
    return types[0] if types and types[0] is not None and len({t and ast.dump(t) for t in types}) == 1 else None


def _generic(name: str, *args: ast.expr | None) -> ast.expr | None:
    known = [a for a in args if a is not None]
    if len(known) < len(args):
        return None
    return ast.Subscript(ast.Name(name, ast.Load()), known[0] if len(known) == 1 else ast.Tuple(known, ast.Load()), ast.Load())


def _elements(values: ast.expr, known: dict[str, ast.expr | None]) -> ast.expr | None:
    """The type of the elements of `values`."""
    match values:
        case ast.Call(ast.Name("range")):
            return ast.Name("int", ast.Load())
        case ast.Call(ast.Name("reversed"), [of]):
            return _elements(of, known)
        case ast.List(items) | ast.Set(items):
            return _one([_type_of(v, known) for v in items])
        case _:
            pass
    match _type_of(values, known):
        case ast.Name("str") as text:
            return text
        case ast.Subscript(ast.Name(cls), elem) if cls not in ("tuple", "dict", "Mapping", "defaultdict"):
            return elem
        case ast.Subscript(ast.Name("tuple"), ast.Tuple([elem, ast.Constant(value)])) if value is ...:
            return elem
        case _:
            return None


def _type_of(value: ast.expr, params: dict[str, ast.expr | None]) -> ast.expr | None:
    """The type of a value that shows it, such as a parameter, a literal, a test, `len(...)`, an object of a class, or a copy. `params`: known names."""
    found = _shown(value, params)
    if found is not None:
        for node in ast.walk(found := copy.deepcopy(found)):
            if isinstance(node, ast.expr) and not hasattr(node, "lineno"):
                ast.copy_location(node, value)
    return found


def _shown(value: ast.expr, params: dict[str, ast.expr | None]) -> ast.expr | None:
    name: str | None = None
    match value:
        case ast.Attribute(ast.Name(itself), field) if f"{itself}.{field}" in params:
            return params[f"{itself}.{field}"]
        case ast.List([_, *_]) | ast.Set([_, *_]):
            return _generic("list" if isinstance(value, ast.List) else "set", _elements(value, params))
        case ast.Tuple([_, _, *_] as items):
            return _generic("tuple", *(_type_of(v, params) for v in items))
        case ast.Dict([_, *_] as keys, values):
            return _generic("dict", _one([k and _type_of(k, params) for k in keys]), _one([_type_of(v, params) for v in values]))
        case ast.BinOp(ast.List() as items, ast.Mult(), _) | ast.BinOp(_, ast.Mult(), ast.List() as items):
            return _type_of(items, params)
        case ast.BinOp(left, ast.Add() | ast.Sub() | ast.Mult() | ast.FloorDiv() | ast.Mod(), right):
            both = _one([_type_of(left, params), _type_of(right, params)])
            return both if isinstance(both, ast.Name) and both.id in ("int", "str") else None
        case ast.IfExp(_, one, other):
            return _one([_type_of(one, params), _type_of(other, params)])
        case ast.Call(ast.Name("list" | "sorted" | "set" | "frozenset" | "deque" as cls), [of, *_]):
            return _generic("list" if cls == "sorted" else cls, _elements(of, params))
        case ast.Call(ast.Name("tuple"), [of]) if (elem := _elements(of, params)) is not None:
            return _generic("tuple", elem, ast.Constant(...))
        case ast.Call(ast.Attribute(original, "copy"), []):
            return _type_of(original, params)
        case ast.Name(param) if param in params:
            known = params[param]
            owned = isinstance(known, ast.Subscript) and isinstance(known.value, ast.Name) and known.value.id == "Own"
            return cast(ast.Subscript, known).slice if owned else known
        case ast.Call(ast.Name("clone"), [original]):
            return _type_of(original, params)
        case ast.Constant(bool() | int() | str() as constant):
            name = type(constant).__name__
        case ast.UnaryOp(ast.USub(), ast.Constant(int())) | ast.Call(ast.Name("len" | "int")):
            name = "int"
        case ast.JoinedStr() | ast.Call(ast.Name("str")):
            name = "str"
        case ast.Compare() | ast.UnaryOp(ast.Not()):
            name = "bool"
        case ast.Call(ast.Name(cls)) if cls[:1].isupper():
            name = cls
        case _:
            pass
    return ast.copy_location(ast.Name(name, ast.Load()), value) if name is not None else None


def field_types(node: ast.ClassDef) -> dict[str, ast.expr]:
    """The fields of a class that has no problems, in the order in which `convert` lists them."""
    init = init_of(node)
    itself = _receiver(init) if init is not None else None
    return cast(dict[str, ast.expr], _types(node, init, itself)) if init is not None and itself is not None else {}


def problems_of(node: ast.ClassDef) -> Iterator[Problem]:
    """What cannot be converted in a class with an `__init__`."""
    init = init_of(node)
    if init is None:
        return
    itself = _receiver(init)
    if itself is None:
        yield init, "the first parameter of `__init__` is `self`, without an annotation or a default"
        return
    if init.decorator_list:
        yield init.decorator_list[0], "`__init__` has no decorators"
    if init.returns is not None and not (isinstance(init.returns, ast.Constant) and init.returns.value is None):
        yield init.returns, "`__init__` returns None"
    if node.type_params:
        yield node, f"the generic class `{node.name}` cannot have an `__init__` yet; use `@dataclass`"
    for stmt in node.body:
        if isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
            yield stmt, "an attribute of the class itself; assign the field in `__init__`, or use a constant of the module"
    types = _types(node, init, itself)
    methods = {m.name for m in node.body if isinstance(m, _FUNCTIONS)}
    seen = set[str]()
    for name, place in _stores(init, itself):
        if types[name] is None and name not in seen:
            yield place, f"the type of `{itself}.{name}` is not known here; annotate it: `{itself}.{name}: T = ...`"
        if name in methods and name not in seen:
            yield place, f"`{node.name}` has a method `{name}` too"
        seen.add(name)
    yield from _uses(node.name, init, itself, set(types), methods)


def _bound(node: ast.AST) -> set[str]:
    """The names that this node gives a value to."""
    match node:
        case ast.arg(name) | ast.Name(name, ast.Store()) | ast.ExceptHandler(name=str() as name) | ast.MatchStar(str() as name) \
                | ast.MatchAs(name=str() as name) | ast.MatchMapping(rest=str() as name):
            return {name}
        case _:
            return set()


def _variables(scope: ast.AST) -> set[str]:
    """The names that belong to a function, a lambda or a comprehension, without those of the scopes inside it."""
    names = set[str]()
    waiting = [*ast.iter_child_nodes(scope)]
    while waiting:
        node = waiting.pop()
        names |= _bound(node)
        if not isinstance(node, _SCOPES):
            waiting += ast.iter_child_nodes(node)
    return names


def _uses(cls: str, init: ast.FunctionDef, itself: str, fields: set[str], methods: set[str]) -> Iterator[Problem]:
    """What `__init__` does that a function which returns the object cannot do, first of all the uses of `self` before there is an object."""
    first = (init.args.posonlyargs or init.args.args)[0]
    allowed = set[int]()
    for call in _clauses(init, "ensures"):
        for arg in call.args:
            if isinstance(arg, ast.Lambda):
                yield arg, f"`__init__` has no result; write about `{itself}`: `ensures({itself}.x == x)`"
            before = [n for c in ast.walk(arg) if isinstance(c, ast.Call) and isinstance(c.func, ast.Name) and c.func.id == "old"
                      for n in ast.walk(c) if isinstance(n, ast.Name) and n.id == itself]
            allowed |= {id(n) for n in ast.walk(arg)}
            for name in before:
                yield name, f"there is no `{itself}` before `__init__`, so `old` cannot be about it"
    for node in ast.walk(init):
        if node is not first and itself in _bound(node):
            yield node, f"`{itself}` is the new object here; use another name"
        if isinstance(node, ast.arg) and node.arg == cls:
            yield node, f"a parameter of `__init__` cannot have the name of the class; use another name for `{cls}`"
        if isinstance(node, ast.Return) and node.value is not None and not (isinstance(node.value, ast.Constant) and node.value.value is None):
            yield node.value, "`__init__` returns None"
        if isinstance(node, ast.Try) and node.finalbody:
            for stmt in (n for s in (*node.body, *node.handlers, *node.orelse) for n in ast.walk(s) if isinstance(n, ast.Return)):
                yield stmt, "`return` in a `try` with `finally`, which could still change the object; put it after the `try`"
        if isinstance(node, ast.Attribute) and _is_field(node, itself) and id(node) not in allowed:
            if node.attr in fields:
                allowed.add(id(node.value))
            elif node.attr in methods:
                allowed.add(id(node.value))
                yield node, f"`{itself}` is not complete in `__init__`, so it has no methods yet; write a function, or call it after `__init__`"
        elif isinstance(node, ast.Name) and node.id == itself and id(node) not in allowed:
            yield node, f"`{itself}` is not complete in `__init__`; only its fields can be used"


def _clauses(init: ast.FunctionDef, word: str) -> Iterator[ast.Call]:
    for block in init.body[:2]:
        if isinstance(block, ast.If) and isinstance(block.test, ast.Name) and block.test.id == "SPEC":
            yield from (s.value for s in block.body if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
                        and isinstance(s.value.func, ast.Name) and s.value.func.id == word)


class _Body(ast.NodeTransformer):
    """The statements of `__init__`, with a variable for each field."""

    def __init__(self, cls: ast.ClassDef, itself: str, fields: Sequence[str]) -> None:
        self.cls = cls
        self.itself = itself
        self.fields = fields
        self.places: dict[str, ast.AST] = {}        # where each field gets its value

    def variable(self, name: str, context: ast.expr_context) -> ast.Name:
        return ast.Name(f"{self.itself}.{name}", context)

    def visit_Attribute(self, node: ast.Attribute) -> ast.expr:
        if _is_field(node, self.itself):
            if isinstance(node.ctx, ast.Store):
                self.places[node.attr] = node
            return ast.copy_location(self.variable(node.attr, node.ctx), node)
        return cast(ast.expr, self.generic_visit(node))

    def visit_AnnAssign(self, node: ast.AnnAssign) -> ast.stmt:
        declared = _is_field(node.target, self.itself)
        self.generic_visit(node)
        if not declared:
            return node
        return ast.copy_location(ast.Pass() if node.value is None else ast.Assign([node.target], node.value), node)

    def visit_Return(self, node: ast.Return) -> ast.stmt:
        return self.made(node)

    def visit_Expr(self, node: ast.Expr) -> ast.stmt:
        match node.value:
            case ast.Call(ast.Name("ensures"), [claim]):
                param = ast.copy_location(ast.arg(self.itself), claim)
                node.value.args = [ast.copy_location(ast.Lambda(ast.arguments([], [param], None, [], [], None, []), claim), claim)]
                return node
            case _:
                return cast(ast.stmt, self.generic_visit(node))

    def made(self, at: ast.stmt | ast.arg) -> ast.stmt:
        """`return` of the object, which has a value for each field by now."""
        call = ast.Call(ast.Attribute(ast.Name(self.cls.name, ast.Load()), NEW, ast.Load()), [self.variable(f, ast.Load()) for f in self.fields], [])
        stmt = ast.Return(call)
        for node in ast.walk(stmt):
            if isinstance(node, (ast.expr, ast.stmt)):
                ast.copy_location(node, at)
        for name, value in zip(self.fields, call.args, strict=True):
            ast.copy_location(value, self.places.get(name, at))
        return stmt


def is_made(stmt: ast.stmt) -> bool:
    """Whether `convert` has added this `return` of the object. It is not needed if the end of `__init__` cannot be reached."""
    return isinstance(stmt, ast.Return) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Attribute) and stmt.value.func.attr == NEW


def convert(tree: ast.Module) -> None:
    """Classes that have problems stay as they are."""
    found = {n.name: n for n in tree.body if isinstance(n, ast.ClassDef) and init_of(n) is not None and not any(problems_of(n))}
    for node in found.values():
        init = init_of(node)
        assert init is not None
        itself = _receiver(init)
        assert itself is not None
        types = field_types(node)
        first = (init.args.posonlyargs or init.args.args).pop(0)
        body = _Body(node, itself, list(types))
        at = int(bool(init.body) and isinstance(init.body[0], ast.Expr) and isinstance(init.body[0].value, ast.Constant))
        at += len(init.body) > at and isinstance(block := init.body[at], ast.If) and isinstance(block.test, ast.Name) and block.test.id == "SPEC"
        made = [cast(ast.stmt, body.visit(s)) for s in init.body]
        variables: list[ast.stmt] = [ast.copy_location(ast.AnnAssign(body.variable(n, ast.Store()), copy.deepcopy(t), None, 1), first) for n, t in types.items()]
        for stmt in variables:
            ast.copy_location(cast(ast.AnnAssign, stmt).target, first)
        init.body = [*made[:at], *variables, *made[at:], body.made(first)]
        init.returns = ast.copy_location(ast.Name(node.name, ast.Load()), init.returns or first)
        init.decorator_list = [ast.copy_location(ast.Name("staticmethod", ast.Load()), first)]
        fields: list[ast.stmt] = [ast.copy_location(ast.AnnAssign(ast.copy_location(ast.Name(n, ast.Store()), t), copy.deepcopy(t), None, 1), t)
                                  for n, t in types.items()]
        node.body = [*fields, *(s for s in node.body if not isinstance(s, ast.AnnAssign))]
        node.decorator_list = [ast.copy_location(ast.Name(NEW, ast.Load()), first)]

    def function(name: ast.expr) -> ast.expr:
        return ast.copy_location(ast.Attribute(name, "__init__", ast.Load()), name) if isinstance(name, ast.Name) and name.id in found else name

    def rename(node: ast.AST, hidden: set[str]) -> None:
        """Calls of the classes, except where `hidden` names mean something else."""
        outside = hidden
        if isinstance(node, _SCOPES):
            hidden = hidden | _variables(node)
        if isinstance(node, ast.Call) and not (isinstance(node.func, ast.Name) and node.func.id in hidden):
            node.func = function(node.func)
        elif isinstance(node, ast.keyword) and node.arg == "default_factory":
            node.value = function(node.value)
        first = node.generators[0].iter if isinstance(node, _COMPREHENSIONS) else None          # Python evaluates it outside
        for child in ast.iter_child_nodes(node):
            if isinstance(child, ast.comprehension):
                for part in ast.iter_child_nodes(child):
                    rename(part, outside if part is first else hidden)
            else:
                rename(child, hidden)

    if found:
        rename(tree, set())
