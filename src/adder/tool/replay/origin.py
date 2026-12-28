"""The source of a module that ordinary Python has imported, with specification functions that can run."""
from __future__ import annotations

import ast
import copy
import sys
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache
from inspect import findsource, isfunction
from typing import Any

from adder.tool.replay.instrument import Formula, decorated, define_ghosts, functions
from adder.tool.source import SourceFile
from adder.tool.surface.blocks import FunctionNode, parse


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
    define_ghosts(tree, src.path, namespace)
    return Origin(src, functions(tree), namespace, {c.name: c.type_params for c in tree.body if isinstance(c, ast.ClassDef)})


def runnable(invariant: Callable[[Any], bool]) -> Callable[[Any], bool]:
    """A class invariant that Python can execute, although it uses the vocabulary of specifications."""
    found = origin(invariant)
    if found is None:
        return invariant
    node = copy.deepcopy(found.nodes[invariant.__qualname__])
    node.decorator_list = []
    node.type_params = found.type_params.get(invariant.__qualname__.partition(".")[0], [])
    defined: dict[str, Any] = {}
    body = ast.fix_missing_locations(ast.Module([Formula([], {}).visit(node)], []))
    exec(compile(body, found.src.path, "exec"), found.namespace, defined)
    made: Callable[[Any], bool] = defined[node.name]
    made.__qualname__ = invariant.__qualname__
    return made
