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

from adder.tool.replay.instrument import Formula, decorated, functions
from adder.tool.source import SourceFile
from adder.tool.surface.blocks import FunctionNode, is_spec_block, parse

_METHOD = "_adder_method"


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
    return partial(runnable(declared), value) if getattr(declared, "__adder_invariant__", False) else getattr(value, name)


@dataclass(frozen=True, slots=True)
class Origin:
    """`namespace`: the names of the module, with `@ghost` functions that Python can execute."""
    src: SourceFile
    nodes: dict[str, FunctionNode]
    namespace: dict[str, Any]
    type_params: dict[str, list[ast.type_param]]                # of the classes


@cache
def origin(function: Callable[..., Any]) -> Origin | None:
    """Where a function of an Adder module comes from. None if it is not from one."""
    module = sys.modules.get(getattr(function, "__module__", ""))
    if module is None or not isfunction(function) or getattr(module, "__file__", None) is None:
        return None
    src = SourceFile(module.__file__ or module.__name__, "".join(findsource(function)[0]))
    if src.edition is None:
        return None
    tree = parse(src)
    namespace = dict(module.__dict__)
    for name, value in module.__dict__.items():
        if isfunction(value) and value.__module__ != module.__name__ and (other := origin(value)) is not None \
                and (node := other.nodes.get(value.__name__)) is not None and decorated(node, "ghost"):
            namespace[name] = other.namespace[value.__name__]
    namespace[_METHOD] = _method
    ghosts = [Runnable([], {}).visit(copy.deepcopy(n)) for n in tree.body if isinstance(n, ast.FunctionDef) and decorated(n, "ghost")]
    exec(compile(ast.fix_missing_locations(ast.Module(ghosts, [])), src.path, "exec"), namespace)
    return Origin(src, functions(tree), namespace, {c.name: c.type_params for c in tree.body if isinstance(c, ast.ClassDef)})


@cache
def runnable(invariant: Callable[[Any], bool]) -> Callable[[Any], bool]:
    """A class invariant that Python can execute, although it uses the vocabulary of specifications."""
    found = origin(invariant)
    if found is None:
        return invariant
    node = copy.deepcopy(found.nodes[invariant.__qualname__])
    node.decorator_list = []
    node.type_params = found.type_params.get(invariant.__qualname__.partition(".")[0], [])
    defined: dict[str, Any] = {}
    body = ast.fix_missing_locations(ast.Module([Runnable([], {}).visit(node)], []))
    exec(compile(body, found.src.path, "exec"), found.namespace, defined)
    made: Callable[[Any], bool] = defined[node.name]
    made.__qualname__ = invariant.__qualname__
    return made
