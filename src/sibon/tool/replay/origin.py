"""The source of a module that ordinary Python has imported, with specification functions that can run."""
from __future__ import annotations

import ast
import copy
import sys
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache, partial
from inspect import findsource, isfunction
from typing import Any, cast

from sibon.tool.replay.instrument import ITEM, QUANTIFIER, Formula, decorated, functions, reading
from sibon.tool.replay.values import Quantifiers, Values, item, meaning
from sibon.tool.source import SourceFile
from sibon.tool.surface.blocks import FunctionNode, is_spec_block, parse_program
from sibon.tool.surface.plain import field_types, init_of

_METHOD = "_sibon_method"


class Runnable(Formula):
    """Specification code outside of a watched run: a contract, a class invariant or a `@ghost` function."""

    def visit_If(self, node: ast.If) -> ast.stmt:
        """The proof steps in a specification function are not executed."""
        return ast.copy_location(ast.Pass(), node) if is_spec_block(node) else cast(ast.stmt, self.generic_visit(node))

    def visit_Call(self, node: ast.Call) -> ast.expr:
        """`c.valid()` can be a class invariant, and the class has it as it was written."""
        found = super().visit_Call(node)
        if isinstance(found, ast.Call) and isinstance(found.func, ast.Attribute) and not found.args and not found.keywords:
            place = [found.func.value, ast.Constant(found.func.attr)]
            found.func = ast.copy_location(ast.Call(ast.Name(_METHOD, ast.Load()), place, []), found.func)
        return found


def _method(value: Any, name: str) -> Callable[[], Any]:
    declared = getattr(value.__class__, name, None)
    return partial(runnable(declared), value) if getattr(declared, "__sibon_invariant__", False) else getattr(value, name)


@dataclass(frozen=True, slots=True)
class Origin:
    """`namespace`: the names of the module, with `@ghost` functions that Python can execute."""
    src: SourceFile
    nodes: dict[str, FunctionNode]
    namespace: dict[str, Any]
    classes: dict[str, ast.ClassDef]


@cache
def origin(function: Callable[..., Any]) -> Origin | None:
    """Where a function of a Sibon module comes from. None if it is not from one."""
    module = sys.modules.get(getattr(function, "__module__", ""))
    if module is None or not isfunction(function) or getattr(module, "__file__", None) is None:
        return None
    src = SourceFile(module.__file__ or module.__name__, "".join(findsource(function)[0]))
    if src.edition is None:
        return None
    tree = reading(parse_program(src, objects=False)[0])                  # ordinary Python calls the class
    namespace = dict(module.__dict__)
    for name, value in module.__dict__.items():
        if meaning(value) is not value:
            namespace[name] = meaning(value)
        if isfunction(value) and value.__module__ != module.__name__ and (other := origin(value)) is not None \
                and (node := other.nodes.get(value.__name__)) is not None and decorated(node, "ghost"):
            namespace[name] = other.namespace[value.__name__]
    namespace[_METHOD], namespace[ITEM], namespace[QUANTIFIER] = _method, item, Quantifiers(Values())
    ghosts = [Runnable([], {}).visit(copy.deepcopy(n)) for n in tree.body if isinstance(n, ast.FunctionDef) and decorated(n, "ghost")]
    exec(compile(ast.fix_missing_locations(ast.Module(ghosts, [])), src.path, "exec"), namespace)
    return Origin(src, functions(tree), namespace, {c.name: c for c in tree.body if isinstance(c, ast.ClassDef)})


@cache
def fields_of(cls: Any) -> dict[str, Any] | None:
    """The annotations of the fields of a class with an `__init__` of its own, as ordinary Python has it."""
    init: Any = cls.__dict__.get("__init__")
    found = origin(init) if init is not None and not hasattr(cls, "__dataclass_fields__") else None
    node = found.classes.get(cls.__name__) if found is not None else None
    if found is None or node is None or init_of(node) is None:
        return None
    return {n: eval(ast.unparse(t), found.namespace) for n, t in field_types(node).items()}


@cache
def runnable(invariant: Callable[[Any], bool]) -> Callable[[Any], bool]:
    """A class invariant that Python can execute, although it uses the vocabulary of specifications."""
    found = origin(invariant)
    if found is None:
        return invariant
    node = copy.deepcopy(found.nodes[invariant.__qualname__])
    node.decorator_list = []
    node.type_params = found.classes[invariant.__qualname__.partition(".")[0]].type_params
    defined: dict[str, Any] = {}
    body = ast.fix_missing_locations(ast.Module([Runnable([], {}).visit(node)], []))
    exec(compile(body, found.src.path, "exec"), found.namespace, defined)
    made: Callable[[Any], bool] = defined[node.name]
    made.__qualname__ = invariant.__qualname__
    return made
