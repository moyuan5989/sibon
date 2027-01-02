"""Contracts as Python functions, for a module that has been executed."""
from __future__ import annotations

import ast
import builtins
import dataclasses
import re
import typing
from collections.abc import Callable, Iterator, Mapping, Sequence
from types import BuiltinMethodType, CodeType, MethodType, ModuleType
from typing import Any

from sibon import Mut
from sibon.tool.replay.instrument import BEFORE, Formula, clauses, decorated, function, parameters
from sibon.tool.replay.values import Before, Table, is_capability
from sibon.tool.source import SourceFile, Span
from sibon.tool.surface.agree import complete
from sibon.tool.surface.blocks import FunctionNode, contract_block, is_private, is_rule

SHOWN = 200                                     # characters of a value in a message
type Arguments = list[Any]


def shorten(text: str) -> str:
    return text if len(text) <= SHOWN else text[:SHOWN] + "..."


def shown(value: Any) -> str:
    return shorten(literal(value))


def literal(value: Any) -> str:
    """As `repr`, but sets are written in the same order every time."""
    if type(value) in (set, frozenset) and value:
        inner = f"{{{', '.join(sorted(map(literal, value), key=lambda s: (len(s), s)))}}}"
        return inner if type(value) is set else f"frozenset({inner})"
    if isinstance(value, Table):
        return value.shown(literal)
    if isinstance(value, BuiltinMethodType | MethodType) and not isinstance(value.__self__, ModuleType):
        return f"{literal(value.__self__)}.{value.__name__}"
    try:
        text = repr(value)
        return re.sub(r"defaultdict\(<class '(\w+)'>", r"defaultdict(\1", text) if "defaultdict(" in text else text
    except ValueError:
        return "a value with an integer that is too large to print"


@dataclasses.dataclass(frozen=True, slots=True)
class Clause:
    span: Span
    text: str
    holds: Callable[..., Any]


@dataclasses.dataclass(frozen=True, slots=True)
class Raises:
    exception: type[Exception]
    condition: Clause | None
    then: Clause | None
    exact: bool = False                         # not its subclasses
    inferred: bool = False                      # no clause declares it, but a `raise` statement lets it out

    def covers(self, error: BaseException) -> bool:
        return type(error) is self.exception if self.exact else isinstance(error, self.exception)


class Contract:
    """The contract of a function whose module has been executed in `namespace`.

    Clauses are functions of the arguments at entry, the arguments now, and the result or the exception.
    `formula`: how a specification becomes an expression that Python can evaluate.
    """

    def __init__(self, src: SourceFile, name: str, node: FunctionNode, namespace: dict[str, Any], formula: type[Formula] = Formula,
                 escapes: Sequence[str] = (), helper: bool = False) -> None:
        self.src = src
        self.formula = formula
        self.name = name
        owner, _, method = name.rpartition(".")
        self.declared = is_capability(namespace.get(owner))     # every call can have another answer
        self.trusted = self.declared or decorated(node, "trusted")
        found: Any = getattr(namespace[owner], method) if owner else namespace[name]
        self.function: Callable[..., Any] = getattr(found, "fget", found)         # of a property
        self.is_property = self.function is not found
        self.own = bool(owner) and not decorated(node, "staticmethod") and not decorated(node, "classmethod")       # the first argument is the object
        variables = [p for made in (namespace.get(owner), self.function) for p in getattr(made, "__type_params__", ())]
        self.namespace = namespace | {p.__name__: p for p in variables} if variables else namespace
        self.params = parameters(node)
        self.keywords = [a.arg for a in node.args.kwonlyargs]
        hints = typing.get_type_hints(self.function, self.namespace, include_extras=True)
        if owner and not decorated(node, "staticmethod"):
            cls: Any = namespace[owner]
            cls = cls[cls.__type_params__] if cls.__type_params__ else cls
            hints = {self.params[0]: Mut[cls] if decorated(node, "mutating") else
                     typing.Annotated[cls, Before(method)] if decorated(node, "invariant") else cls, **hints}
        self.hints = [hints[p] for p in self.params]
        self.midway = [typing.Annotated[namespace[owner], Before("")], *self.hints[1:]] if helper else self.hints       # for a call on its own object
        self.allowed = self.midway if is_private(name) else self.hints
        self.changed = [i for i, h in enumerate(self.hints) if typing.get_origin(h) is Mut]
        self.result = hints["return"]
        block = contract_block(node)
        body = block.body if block is not None else []
        self.requires = [self._clause(c.args[0]) for c in clauses(body, "requires")]
        self.ensures = [self._clause(c.args[0]) for c in clauses(body, "ensures")]
        self.decreases = [self._clause(a) for c in clauses(body, "decreases") for a in c.args]
        self.raises = [Raises(eval(ast.unparse(c.args[0]), self.namespace), self._clause(c.args[1]) if len(c.args) > 1 else None,
                              self._clause(c.keywords[0].value) if c.keywords else None, exact=complete(node) is not None)
                       for c in clauses(body, "raises")]
        anything = Clause(src.span(node), "True", lambda *_: True) if is_rule(name, node) else None
        self.raises += [Raises(self.namespace.get(e) or getattr(builtins, e), None, anything, exact=True, inferred=True) for e in escapes]

    def _clause(self, expr: ast.expr) -> Clause:
        result, params = "_sibon_result", self.params
        if isinstance(expr, ast.Lambda):
            args = expr.args.posonlyargs + expr.args.args
            result, expr = args[0].arg, expr.body
            params = ["_sibon_hidden" if p == result else p for p in params]
        body = function([BEFORE, *params, result], self.formula(params, {}).of(expr))
        whole = ast.fix_missing_locations(ast.Expression(ast.copy_location(body, expr)))
        return Clause(self.src.span(expr), self.src.segment(expr), eval(compile(whole, self.src.path, "eval"), self.namespace))

    def call(self, args: Arguments) -> Any:
        """The result, or the coroutine of an async function."""
        count = len(args) - len(self.keywords)
        return self.function(*args[:count], **dict(zip(self.keywords, args[count:], strict=True)))

    def shown(self, args: Sequence[Any], names: Mapping[int, str] | None = None) -> str:
        """A call. Arguments with a name are written as that name, and a method is then called on its object."""
        names = names or {}
        count = len(args) - len(self.keywords)
        texts = [names.get(i) or literal(v) for i, v in enumerate(args)]
        parts = texts[:count] + [f"{k}={text}" for k, text in zip(self.keywords, texts[count:], strict=True)]
        if self.own and 0 in names:
            method = f"{names[0]}.{self.name.rpartition('.')[2]}"
            return method if self.is_property else f"{method}({', '.join(parts[1:])})"
        return f"{self.name.removesuffix('.__init__')}({', '.join(parts)})"

    def brief(self, args: Sequence[Any]) -> str:
        return shorten(self.shown(args))

    @property
    def codes(self) -> Iterator[CodeType]:
        """The code of the function and of its clauses, with everything that is nested in them."""
        found = [*self.requires, *self.ensures, *self.decreases, *(c for r in self.raises for c in (r.condition, r.then) if c)]
        yield from self.body_codes
        for clause in found:
            yield from _nested(clause.holds)

    @property
    def body_codes(self) -> Iterator[CodeType]:
        return _nested(self.function)


def _nested(function_: Callable[..., Any]) -> Iterator[CodeType]:
    waiting: list[CodeType] = [typing.cast(Any, function_).__code__]
    while waiting:
        code = waiting.pop()
        yield code
        waiting += [c for c in code.co_consts if isinstance(c, CodeType)]
