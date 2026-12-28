"""Classes with a base class, as classes without one.

A class is in the same module as its base, so all subclasses are known. Each class gets the fields and methods that it
inherits as its own. In an annotation, in `isinstance` and in a pattern, the name of a base means any of its classes.
"""
from __future__ import annotations

import ast
import copy
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, field

from sibon.tool.surface.blocks import FunctionNode, contract_block, has_docstring

type Problem = tuple[ast.AST, str]

_KINDS = "property", "staticmethod", "classmethod", "invariant"
_FUNCTIONS = ast.FunctionDef, ast.AsyncFunctionDef


@dataclass
class Class:
    node: ast.ClassDef
    base: Class | None
    abc: bool                                                      # it has `ABC` as a base, or its base has
    fields: list[ast.AnnAssign] = field(default_factory=list[ast.AnnAssign])            # with the inherited ones
    methods: dict[str, FunctionNode] = field(default_factory=dict[str, FunctionNode])   # with the inherited ones
    family: list[Class] = field(default_factory=list["Class"])     # itself and its subclasses, without the abstract ones

    @property
    def abstract(self) -> bool:
        return self.abc and any("abstractmethod" in marks(m) for m in self.methods.values())

    @property
    def plain(self) -> bool:
        """Whether it has neither fields nor the equality of a data class."""
        return _data(self.node) is None and (self.base is None or self.base.plain)

    @property
    def names(self) -> list[str]:
        return [f.target.id for f in self.fields if isinstance(f.target, ast.Name)]


def marks(node: FunctionNode) -> list[str]:
    return [d.id for d in node.decorator_list if isinstance(d, ast.Name)]


def _data(node: ast.ClassDef) -> ast.expr | None:
    for decorator in node.decorator_list:
        target = decorator.func if isinstance(decorator, ast.Call) else decorator
        if isinstance(target, ast.Name) and target.id == "dataclass":
            return decorator
    return None


def _frozen(node: ast.ClassDef) -> bool:
    data = _data(node)
    return isinstance(data, ast.Call) and any(k.arg == "frozen" and isinstance(k.value, ast.Constant) and k.value.value is True for k in data.keywords)


def _parameters(node: FunctionNode) -> list[str]:
    return [a.arg for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs]


def classes_of(tree: ast.Module, part: Callable[[ast.AST], int] = lambda _: 0) -> tuple[dict[str, Class], list[Problem]]:
    """The classes that can have a base or be one, in the order of the file, and what is wrong with them."""
    has_abc = any(isinstance(s, ast.ImportFrom) and s.module == "abc" and any(a.name == "ABC" and a.asname is None for a in s.names)
                  for s in tree.body)
    found: dict[str, Class] = {}
    problems: list[Problem] = []
    for node in (s for s in tree.body if isinstance(s, ast.ClassDef)):
        names = [b.id if isinstance(b, ast.Name) else "?" for b in node.bases]
        base = found.get(names[0]) if len(names) == 1 else None
        if names and base is None and not (names == ["ABC"] and has_abc and "ABC" not in found):
            continue
        if base is not None and part(base.node) != part(node):
            problems.append((node, f"`{node.name}` is not in the module of its base `{base.node.name}`"))
            continue
        made = Class(node, base, names == ["ABC"] or base is not None and base.abc)
        problems += _inherit(made)
        found[node.name] = made
        above: Class | None = made
        while above is not None and not made.abstract:
            above.family.append(made)
            above = above.base
    return found, problems


def _inherit(cls: Class) -> Iterator[Problem]:
    node, base = cls.node, cls.base
    own = [s for s in node.body if isinstance(s, _FUNCTIONS)]
    fields = [s for s in node.body if isinstance(s, ast.AnnAssign)]
    if base is not None:
        cls.fields, cls.methods = [*base.fields], {**base.methods}
        name = f"`{base.node.name}`"
        if node.type_params or base.node.type_params:
            yield node, "a generic class has no base and no subclasses"
        if not base.plain and _data(node) is not None and _frozen(node) != _is_frozen(base):
            yield node, f"`{node.name}` and its base {name} must both be frozen, or neither"
        for stmt in fields:
            if isinstance(stmt.target, ast.Name) and stmt.target.id in (*base.names, *base.methods):
                yield stmt, f"{name} already has a member `{stmt.target.id}`"
        for method in own:
            old = base.methods.get(method.name)
            if method.name in base.names:
                yield method, f"{name} already has a field `{method.name}`"
            elif old is not None and "invariant" in marks(old):
                yield method, f"`{method.name}` is an invariant of {name}, which holds for its subclasses too"
            elif old is not None and any((k in marks(old)) != (k in marks(method)) for k in _KINDS):
                yield method, f"`{method.name}` must be the same kind of method as in {name}"
            elif old is not None and contract_block(old) is not None and _parameters(old) != _parameters(method):
                yield method, f"the contract of `{base.node.name}.{method.name}` applies here too, so the parameters must have the same names"
    if fields and _data(node) is None and (base is not None or cls.abc):
        yield node, f"`{node.name}` declares fields, so it needs `@dataclass(slots=True)`"
    cls.fields += fields
    for method in own:
        if "abstractmethod" in marks(method) and not cls.abc:
            yield method, f"`@abstractmethod` has no effect here: `{node.name}` does not inherit from `ABC`"
        cls.methods[method.name] = method
    if (base is not None or cls.abc) and cls.plain and not cls.abstract:
        yield node, f"`{node.name}` has objects, so it needs `@dataclass(slots=True)` or `@dataclass(frozen=True, slots=True)`"


def _is_frozen(cls: Class) -> bool:
    return _frozen(cls.node) if _data(cls.node) is not None or cls.base is None else _is_frozen(cls.base)


def flatten(tree: ast.Module, part: Callable[[ast.AST], int]) -> None:
    classes, problems = classes_of(tree, part)
    if problems or not any(c.base is not None or c.abc for c in classes.values()):
        return
    _Bases(classes).visit(tree)
    made = {cls.node: _whole(cls) for cls in classes.values() if cls.base is not None or cls.abc}
    for node, whole in made.items():                               # only now, because subclasses copy the methods
        node.body, node.bases, node.decorator_list = whole


def _whole(cls: Class) -> tuple[list[ast.stmt], list[ast.expr], list[ast.expr]]:
    data = _data(cls.node)
    if cls.abstract:                                               # it has no objects; its static methods can be called
        kept: list[ast.stmt] = [_plain(m) for m in cls.methods.values() if {"staticmethod", "classmethod"} & {*marks(m)} and "abstractmethod" not in marks(m)]
        return kept or [ast.copy_location(ast.Pass(), cls.node)], [ast.copy_location(ast.Name("ABC", ast.Load()), cls.node)], []
    above = cls
    while data is None and above.base is not None:
        above = above.base
        data = _data(above.node)
    own = {s for s in cls.node.body if isinstance(s, _FUNCTIONS)}
    methods = [_plain(m if m not in own else _with_contract(m, cls.base.methods.get(name) if cls.base is not None else None))
               for name, m in cls.methods.items()]
    return [*copy.deepcopy(cls.fields), *methods] or [ast.copy_location(ast.Pass(), cls.node)], [], [copy.deepcopy(data)] if data is not None else []


def _plain(node: FunctionNode) -> FunctionNode:
    made = copy.deepcopy(node)
    made.decorator_list = [d for d in made.decorator_list if not (isinstance(d, ast.Name) and d.id in ("abstractmethod", "override"))]
    return made


def _with_contract(node: FunctionNode, old: FunctionNode | None) -> FunctionNode:
    """A method has the contract of the one that it overrides. With a contract of its own, it keeps the `ensures` of the other."""
    inherited = contract_block(old) if old is not None else None
    if inherited is None:
        return node
    made, whole = copy.deepcopy(node), copy.deepcopy(inherited)
    own = contract_block(made)
    if own is None:
        made.body.insert(int(has_docstring(made.body)), whole)
    else:
        own.body += [s for s in whole.body if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
                     and isinstance(s.value.func, ast.Name) and s.value.func.id == "ensures"]
    return made


class _Bases(ast.NodeTransformer):
    """Replaces the name of a base by the classes that it stands for."""

    def __init__(self, classes: dict[str, Class]) -> None:
        self.classes = {n: c for n, c in classes.items() if c.family and c.family != [c]}

    def generic_visit(self, node: ast.AST) -> ast.AST:
        if isinstance(node, (ast.arg, ast.AnnAssign)) and node.annotation is not None:
            node.annotation = self._type(node.annotation)
        elif isinstance(node, _FUNCTIONS) and node.returns is not None:
            node.returns = self._type(node.returns)
        elif isinstance(node, ast.TypeAlias):
            node.value = self._type(node.value)
        elif isinstance(node, ast.TypeVar) and node.bound is not None:
            node.bound = self._type(node.bound)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Subscript):
            node.func.slice = self._type(node.func.slice)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "isinstance" and len(node.args) == 2:
            node.args[1] = self._chosen(node.args[1])
        return super().generic_visit(node)

    def _type(self, expr: ast.expr) -> ast.expr:
        types = _Types(self.classes)
        found = types.visit(expr)
        assert isinstance(found, ast.expr)
        return found

    def _chosen(self, expr: ast.expr) -> ast.expr:
        names = expr.elts if isinstance(expr, ast.Tuple) else [expr]
        if not any(isinstance(n, ast.Name) and n.id in self.classes for n in names):
            return expr
        parts = [p for n in names for p in (_names(self.classes[n.id], n) if isinstance(n, ast.Name) and n.id in self.classes else [n])]
        return ast.copy_location(ast.Tuple(parts, ast.Load()), expr)

    def visit_Match(self, node: ast.Match) -> ast.stmt:
        """Alternatives cannot bind names, so a pattern that does becomes one `case` for each class."""
        cases: list[ast.match_case] = []
        for case in node.cases:
            found = self.visit(case)
            assert isinstance(found, ast.match_case)
            options = found.pattern.patterns if isinstance(found.pattern, ast.MatchOr) else []
            split = len(options) > 1 and isinstance(options[0], ast.MatchClass) and is_family([o.cls for o in options if isinstance(o, ast.MatchClass)]) \
                and any(isinstance(n, (ast.MatchAs, ast.MatchStar)) and n.name is not None for n in ast.walk(options[0]))
            for option in options if split else [found.pattern]:
                cases.append(copy.deepcopy(found))
                cases[-1].pattern = option
        node.subject, node.cases = self.visit(node.subject), cases
        return node

    def visit_MatchClass(self, node: ast.MatchClass) -> ast.pattern:
        self.generic_visit(node)
        cls = self.classes.get(node.cls.id) if isinstance(node.cls, ast.Name) else None
        if cls is None or len(node.patterns) > len(cls.fields) or not {*node.kwd_attrs} <= {*cls.names}:
            return node
        made: list[ast.pattern] = []
        for name in _names(cls, node.cls):
            option = copy.deepcopy(node)
            option.cls = name
            made.append(option)
        return made[0] if len(made) == 1 else ast.copy_location(ast.MatchOr(made), node)


class _Types(ast.NodeTransformer):
    def __init__(self, classes: dict[str, Class]) -> None:
        self.classes = classes

    def visit_Name(self, node: ast.Name) -> ast.expr:
        cls = self.classes.get(node.id)
        if cls is None:
            return node
        first, *others = _names(cls, node)
        for name in others:
            first = ast.copy_location(ast.BinOp(first, ast.BitOr(), name), node)
        return first


def _names(cls: Class, at: ast.expr) -> list[ast.expr]:
    return [ast.copy_location(ast.Name(c.node.name, ast.Load()), at) for c in cls.family]


def is_family(classes: Sequence[ast.expr]) -> bool:
    """Whether the names were written as one name of a base, so that a value need not be able to have each of these classes."""
    return len({(getattr(c, "lineno"), getattr(c, "col_offset")) for c in classes}) < len(classes)
