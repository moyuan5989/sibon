"""Module-level names: annotations, records, exceptions, functions and imports."""
from __future__ import annotations

import ast
import copy
from collections.abc import Callable, Generator, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from types import EllipsisType
from typing import TYPE_CHECKING, Literal

from sibon.tool.diag import Fix
from sibon.tool.source import SourceFile
from sibon.tool.surface.blocks import FunctionNode, body_after_docstring, contract_block
from sibon.tool.surface.fixes import ensure_import
from sibon.tool.surface.plain import NEW
from sibon.tool.surface.names import BUILTIN_NAMES, RAISABLE, SPECIAL_METHODS, VOCABULARY, exceptions
from sibon.tool.types.ty import (
    BOOL, INT, NONE, STR, UNKNOWN, Cap, Choice, DequeOf, DictOf, Fn, ListOf, MapView, Member, New, Prim, Record, SeqView, SetOf,
    TupleFix, TupleOf, Ty, Union, Var, factory, indistinguishable, is_value, members, rebuilt, runtime_class, show, union,
)

if TYPE_CHECKING:
    from typing_extensions import TypeIs

type Mode = Literal["ro", "mut", "own"]

UNSUPPORTED_TYPES = frozenset({"frozendict", "bytes", "Set", "Final",
                               "Self", "TypeVar", "Hashable", "Iterable", "Iterator", "Awaitable", "Coroutine"})
# What to write instead of a part of the language that this version does not have.
INSTEAD = {
    "Protocol classes without `Capability`": "take a `Callable` parameter, or a union of data classes",
    "type parameters of an exception class or a capability": "write the class for one type",
    "`@trusted` async functions": "take a capability with an `async` method",
    "`with`": "open and close resources in an ordinary Python module, or in the body of a `@trusted` function",
    "generic methods": "write a function",
    "`@trusted` methods": "write a `@trusted` function that takes the object",
    "a lemma without a proof": "write the claim with `assume(...)`, which is reported",
    "`frozendict`": "use a tuple of pairs, or a dict",
    "`bytes`": "use `tuple[int, ...]`",
    "`Iterable`": "take a `Sequence`",
    "`Iterator`": "return a list",
    "`Final`": "a constant of the module needs no annotation",
    "`Set`": "take a `frozenset`, or a `set` that the function only reads",
    "`forall` over a type parameter, functions or capabilities": "use `all(... for x in ...)` over a collection",
    "`forall` and `exists` in a class invariant": "use `all(...)` or `any(...)` over a range or a collection",
    "`prove`": "use `assert` in a proof block, or a lemma",
    "`reveal`": "definitions are always visible",
    "`@opaque`": "leave it out",
    "`@transparent`": "leave it out",
    "`diverges()`": "give the loop or the recursion a measure with `decreases(...)`",
}
PARAMETER_TYPES = frozenset({"Mut", "Own", "Sequence", "Mapping", "Callable"})
_EXAMPLES = {"list": "list[int]", "dict": "dict[str, int]", "tuple": "tuple[int, ...]", "set": "set[int]",
             "frozenset": "frozenset[int]"}
INT_BOUNDS = frozenset({"Ge", "Gt", "Le", "Lt"})
LENGTH_BOUNDS = frozenset({"MinLen", "MaxLen"})
REFINING = frozenset({"Annotated", "Literal"})     # what restricts the values of a type
EXCEPTION_ATTRIBUTES = frozenset(name for name in dir(BaseException) if not name.startswith("_"))
SPECIAL_RESULTS: dict[str, Ty] = {
    **dict.fromkeys(("__contains__", "__lt__", "__le__", "__gt__", "__ge__"), BOOL), **dict.fromkeys(("__str__", "__repr__"), STR), "__len__": INT,
}
SUPPORTED_DECORATORS = frozenset({"ghost", "lemma", "trusted"})
METHOD_DECORATORS = frozenset({"mutating", "invariant", "property", "staticmethod"})


LONGEST_INSTANCE = 300          # the length of its name
MOST_INSTANCES = 64             # of one class
type Message = tuple[str, ast.AST, str, Fix | None]


class Reporter:
    """Where diagnostics go. The checker supplies the implementation."""

    def __init__(self, emit: Callable[[str, ast.AST, str, Fix | None], None]) -> None:
        self._emit = emit

    def report(self, code: str, node: ast.AST, message: str, fix: Fix | None = None) -> None:
        self._emit(code, node, message, fix)

    def later(self, node: ast.AST, what: str, advice: str | None = None) -> None:
        """Report a part of the language that this version does not have."""
        advice = advice or INSTEAD.get(what)
        self.report("U001", node, f"{what}: not in this version" + (f"; {advice}" if advice else ""))

    @contextmanager
    def captured(self) -> Generator[list[Message]]:
        """Collect what is reported instead of reporting it."""
        found: list[Message] = []

        def keep(code: str, node: ast.AST, message: str, fix: Fix | None) -> None:
            found.append((code, node, message, fix))

        saved, self._emit = self._emit, keep
        try:
            yield found
        finally:
            self._emit = saved


@dataclass(frozen=True, slots=True)
class ParamInfo:
    name: str
    ty: Ty
    mode: Mode = "ro"
    has_default: bool = False
    keyword_only: bool = False
    positional_only: bool = False


@dataclass(frozen=True, slots=True)
class Function:
    name: str                       # "f", or "Record.method"
    node: FunctionNode
    params: tuple[ParamInfo, ...]
    result: Ty
    ghost: bool = False             # only specifications and proofs can use it; true of every lemma
    lemma: bool = False
    trusted: bool = False           # nobody checks its body
    raises: bool = False            # its contract declares an exception, or a `raise` statement lets one out
    partial: bool = False           # it has a precondition or a refined parameter
    invariant: bool = False         # what holds for every object of its class
    is_async: bool = False
    static: bool = False            # a method without `self`
    attribute: bool = False         # a property: it is called without parentheses
    supported: bool = True
    types: tuple[Ty, ...] = ()      # what its type parameters stand for: themselves, or the types of one kind of call
    origin: str | None = None       # the generic function that this is an instance of
    escapes: tuple[str, ...] = ()   # the exceptions that it raises and that no clause declares

    @property
    def generic(self) -> bool:
        return bool(self.types) and self.origin is None

    @property
    def type_names(self) -> list[str]:
        return [p.name for p in self.node.type_params if isinstance(p, ast.TypeVar)]

    @property
    def declared(self) -> bool:
        """A method of a capability: the host implements it."""
        owner = self.params[0].ty if self.params else None
        return isinstance(owner, Cap) and self.name.startswith(f"{owner.name}.")

    @property
    def effect(self) -> bool:
        """Its result is not determined by its arguments."""
        return self.is_async or any(isinstance(p.ty, Cap) for p in self.params)

    @property
    def procedure(self) -> bool:
        return self.effect or any(p.mode == "mut" for p in self.params)


@dataclass(frozen=True, slots=True)
class RecordInfo:
    name: str
    node: ast.ClassDef
    fields: tuple[ParamInfo, ...]
    mutable: bool = False
    methods: dict[str, Function] = field(default_factory=dict[str, Function])
    types: tuple[Ty, ...] = ()      # what its type parameters stand for: themselves, or the types of one use
    params: tuple[Var, ...] = ()    # its type parameters

    @property
    def abstract(self) -> bool:
        return bool(self.node.bases)

    @property
    def plain(self) -> bool:
        """Whether it has an `__init__` of its own, and so none of the methods that `@dataclass` makes."""
        return any(isinstance(d, ast.Name) and d.id == NEW for d in self.node.decorator_list)

    @property
    def ty(self) -> Record:
        return Record(self.name, self.mutable, self.types, self.params)

    @property
    def generic(self) -> bool:
        return bool(self.params) and self.types == self.params

    @property
    def type_names(self) -> dict[str, Ty]:
        return {p.name: ty for p, ty in zip(self.params, self.types, strict=True)}

    @property
    def invariants(self) -> list[Function]:
        return [m for m in self.methods.values() if m.invariant]

    def invariants_before(self, one: Function | None) -> list[Function]:
        """The ones that an invariant can rely on: those above it. Without `one`, all."""
        names = [m.name for m in self.invariants]
        return self.invariants[:names.index(one.name)] if one is not None and one.name in names else self.invariants

    def field_type(self, name: str) -> Ty | None:
        return next((f.ty for f in self.fields if f.name == name), None)


@dataclass(frozen=True, slots=True)
class CapabilityInfo:
    name: str
    node: ast.ClassDef
    methods: dict[str, Function] = field(default_factory=dict[str, Function])

    @property
    def ty(self) -> Cap:
        return Cap(self.name)


@dataclass(frozen=True, slots=True)
class EnumInfo:
    name: str
    node: ast.ClassDef
    members: dict[str, Member]
    methods: dict[str, Function] = field(default_factory=dict[str, Function])

    @property
    def ty(self) -> Choice:
        return Choice(self.name, tuple(self.members))

    @property
    def value_type(self) -> Ty:
        return next((STR if isinstance(m.value, str) else INT for m in self.members.values()), UNKNOWN)


@dataclass(frozen=True, slots=True)
class ExceptionInfo:
    name: str
    node: ast.ClassDef | None
    fields: tuple[ParamInfo, ...] | None    # None: takes at most a message
    base: str = "Exception"


BUILTIN_EXCEPTIONS = {name: ExceptionInfo(name, None, None) for name in sorted(RAISABLE)}


def has_loop(fn: Function) -> bool:
    return any(isinstance(n, (ast.For, ast.While)) for n in ast.walk(fn.node))


@dataclass
class Module:
    functions: dict[str, Function] = field(default_factory=dict[str, Function])
    records: dict[str, RecordInfo] = field(default_factory=dict[str, RecordInfo])
    enums: dict[str, EnumInfo] = field(default_factory=dict[str, EnumInfo])
    capabilities: dict[str, CapabilityInfo] = field(default_factory=dict[str, CapabilityInfo])
    newtypes: dict[str, New] = field(default_factory=dict[str, New])
    exceptions: dict[str, ExceptionInfo] = field(default_factory=lambda: dict(BUILTIN_EXCEPTIONS))
    constants: dict[str, Ty] = field(default_factory=dict[str, Ty])
    constant_nodes: list[ast.Assign | ast.AnnAssign] = field(default_factory=list[ast.Assign | ast.AnnAssign])
    aliases: dict[str, ast.expr] = field(default_factory=dict[str, ast.expr])
    vocabulary: dict[str, str] = field(default_factory=dict[str, str])      # local name -> imported name
    unsupported: set[str] = field(default_factory=set[str])                 # defined, but not implemented yet

    def raised_as(self, name: str) -> tuple[str, ...]:
        """The classes of the exceptions that `except name` catches, and that a function with `raises(name)` can raise."""
        found = [*exceptions(name)]
        for info in self.exceptions.values():                      # a base comes before its subclasses
            if info.base in found and info.name not in found:
                found.append(info.name)
        return tuple(found)

    @property
    def written(self) -> dict[str, Function]:
        """The functions and the methods of the source text."""
        return {n: fn for n, fn in self.everything.items() if fn.origin is None}

    @property
    def everything(self) -> dict[str, Function]:
        """The functions, their instances, and the methods."""
        classes: list[RecordInfo | EnumInfo | CapabilityInfo] = [*self.records.values(), *self.enums.values(), *self.capabilities.values()]
        return self.functions | {m.name: m for info in classes for m in info.methods.values()}


def record_of_calls(method: Function) -> Record:
    """The type of the elements of `calls(c.m)`."""
    return Record(f"{method.name}.Call")


def calls_info(method: Function) -> RecordInfo:
    """`sibon.Call` for one method of a capability. Its annotations are the ones of the method."""
    own = method.params[1:]
    given = method.node.args
    annotations = [a.annotation for a in (given.posonlyargs + given.args)[1:] if a.annotation is not None]
    returns = method.node.returns or ast.Constant(None)
    result: ast.expr = returns if method.result == NONE else ast.BinOp(returns, ast.BitOr(), ast.Constant(None))
    of_args = ast.Subscript(ast.Name("tuple", ast.Load()), ast.Tuple(annotations, ast.Load()), ast.Load())
    fields: list[tuple[str, Ty, ast.expr]] = [
        ("args", TupleFix(tuple(p.ty for p in own)), of_args), ("result", union((method.result, NONE)), result),
        ("ok", BOOL, ast.Name("bool", ast.Load()))]
    body: list[ast.stmt] = [ast.AnnAssign(ast.Name(n, ast.Store()), annotation, None, 1) for n, _, annotation in fields]
    node = ast.ClassDef(f"{method.name}.Call", [], [], body, [], [])
    return RecordInfo(node.name, node, tuple(ParamInfo(n, ty) for n, ty, _ in fields))


def loop_counter(stmt: ast.For) -> str | None:
    """The variable that counts the rounds of `for i in range(...)` or `for i, x in enumerate(...)`.

    Invariants can name it: it has the value of the coming round, and after the last round the value that would follow.
    """
    source, target = stmt.iter, stmt.target
    if isinstance(source, ast.Call) and isinstance(source.func, ast.Name):
        if source.func.id == "enumerate" and isinstance(target, ast.Tuple):
            target = target.elts[0]
        elif source.func.id != "range":
            return None
        if isinstance(target, ast.Name) and target.id != "_":
            return target.id
    return None


def decorator_names(node: FunctionNode | ast.ClassDef) -> list[str]:
    targets = [d.func if isinstance(d, ast.Call) else d for d in node.decorator_list]
    return [t.id if isinstance(t, ast.Name) else t.attr if isinstance(t, ast.Attribute) else "?" for t in targets]


def checked_nodes(tree: ast.Module) -> Iterator[ast.AST]:
    """Every node outside the bodies of `@trusted` functions. Their contracts are included."""
    waiting: list[ast.AST] = [tree]
    while waiting:
        node = waiting.pop()
        yield node
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and "trusted" in decorator_names(node):
            contract = contract_block(node)
            waiting += [c for c in ast.iter_child_nodes(node) if c not in node.body or c is contract]
        else:
            waiting += ast.iter_child_nodes(node)


def _evaluated(stmt: ast.stmt) -> Iterator[ast.expr]:
    """What Python evaluates when it runs a definition: neither annotations nor the bodies of functions."""
    match stmt:
        case ast.Assign(value=value) | ast.AnnAssign(value=ast.expr() as value):
            yield value
        case ast.FunctionDef() | ast.AsyncFunctionDef():
            yield from stmt.decorator_list
            yield from stmt.args.defaults
            yield from (d for d in stmt.args.kw_defaults if d is not None)
        case ast.ClassDef():
            yield from stmt.decorator_list
            yield from stmt.bases
            for part in stmt.body:
                yield from _evaluated(part)
        case _:
            pass


def _has_all_values(ty: Ty) -> bool:
    """Whether a value of the type can be anything, and not only what a host or a caller makes."""
    match ty:
        case Cap() | Fn():
            return False
        case TupleFix(items) | Union(items):
            return all(map(_has_all_values, items))
        case ListOf(elem) | DequeOf(elem) | TupleOf(elem) | SetOf(elem):
            return _has_all_values(elem)
        case DictOf(key, value):
            return _has_all_values(key) and _has_all_values(value)
        case _:
            return True


class Collector:
    """Builds the symbol table. Bodies are checked later, once every signature is known."""

    def __init__(self, src: SourceFile, tree: ast.Module, reporter: Reporter) -> None:
        self.src = src
        self.tree = tree
        self.reporter = reporter
        self.module = Module()
        self.defined: dict[str, ast.stmt] = {}
        self.limits: list[ast.Name] = []                        # constants in refinements such as `Ge(LIMIT)`
        self.early: set[str] = set()                            # definitions that use a name before it has a value
        self._alias_nodes: dict[str, ast.TypeAlias] = {}
        self._aliases: dict[str, tuple[Ty, bool]] = {}
        self._new_types: list[tuple[str, ast.Call]] = []
        self._resolving: list[str] = []
        self.type_names: Mapping[str, Ty] = {}                  # the type parameters of the current function and class
        self.made: list[tuple[ast.AST, RecordInfo, list[Message]]] = []     # uses of generic classes, and what they stand for
        self._open: list[tuple[ast.AST, str]] = []              # the ones that have no methods yet
        self._ready = False                                     # whether every class has its methods

    def report(self, code: str, node: ast.AST, message: str) -> None:
        self.reporter.report(code, node, message)

    def collect(self) -> Module:
        classes: list[ast.ClassDef] = []
        functions: list[FunctionNode] = []
        defined = self.defined
        for stmt in self.tree.body:
            for name in self._declare(stmt, classes, functions):
                if name in defined:
                    self.report("S403", stmt, f"`{name}` is already defined at module level")
                defined[name] = stmt
        self._check_names()
        self._check_order()
        for name, call in self._new_types:
            self._new_type(name, call)
        for name in self._alias_nodes:
            self._alias(name)
        for cls in classes:
            if cls.name not in self.module.capabilities and cls.name not in self.module.enums:
                self._collect_fields(cls)
        for _, name in self._open:                              # it grows
            self._fill(name)
        self._check_finite()
        for fn in functions:
            self.module.functions[fn.name] = self._signature(fn, None)
        for cls in classes:
            info = self.module.records.get(cls.name) or self.module.enums.get(cls.name) or self.module.capabilities.get(cls.name)
            if info is not None:
                self._collect_methods(info)
        self._ready = True
        self._finish()
        return self.module

    def _declare(self, stmt: ast.stmt, classes: list[ast.ClassDef], functions: list[FunctionNode]) -> Sequence[str]:
        """Record a top-level statement, and return the names it defines."""
        module = self.module
        match stmt:
            case ast.ImportFrom():
                return self._import(stmt)
            case ast.Import():
                for alias in stmt.names:
                    module.unsupported.add(alias.asname or alias.name.split(".")[0])
                    self.reporter.later(stmt, f"`import {alias.name}`", f"use `from {alias.name} import ...`")
            case ast.ClassDef():
                self._declare_class(stmt, classes)
                return (stmt.name,)
            case ast.FunctionDef() | ast.AsyncFunctionDef():
                functions.append(stmt)
                return (stmt.name,)
            case ast.TypeAlias():
                self._alias_nodes[stmt.name.id] = stmt
                module.aliases[stmt.name.id] = stmt.value
                return (stmt.name.id,)
            case ast.Assign() | ast.AnnAssign():
                target = stmt.targets[0] if isinstance(stmt, ast.Assign) else stmt.target
                assert isinstance(target, ast.Name)
                if isinstance(stmt.value, ast.Call) and self._head(stmt.value.func) == "NewType":
                    self._new_types.append((target.id, stmt.value))
                else:
                    module.constant_nodes.append(stmt)
                return (target.id,)
            case _:
                pass
        return ()

    def _import(self, stmt: ast.ImportFrom) -> Sequence[str]:
        name = stmt.module or ""
        if name == "__future__":
            return ()
        known = name in ("typing", "dataclasses", "enum", "bisect", "heapq", "collections", "collections.abc", "abc", "annotated_types", "sibon", "sibon.aio")
        if not known:
            self.reporter.later(stmt, f"names from the module `{name}`", "import a library in the body of a `@trusted` function")
        for alias in stmt.names:
            if known:
                self.module.vocabulary[alias.asname or alias.name] = alias.name
            else:
                self.module.unsupported.add(alias.asname or alias.name)
        return [alias.asname or alias.name for alias in stmt.names]

    def _check_names(self) -> None:
        """S401 for names that no part of the file binds, wherever they occur: annotations and decorators too."""
        bound: set[str] = {*BUILTIN_NAMES, "_"}
        nodes = list(checked_nodes(self.tree))
        for node in nodes:
            match node:
                case ast.Name(id=name, ctx=ast.Store()) | ast.arg(arg=name) | ast.TypeVar(name=name) \
                        | ast.FunctionDef(name=name) | ast.AsyncFunctionDef(name=name) | ast.ClassDef(name=name):
                    bound.add(name)
                case ast.ExceptHandler(name=str(name)) | ast.MatchAs(name=str(name)):
                    bound.add(name)
                case ast.Import(names=aliases) | ast.ImportFrom(names=aliases):
                    bound.update(alias.asname or alias.name.split(".")[0] for alias in aliases)
                case _:
                    pass
        for node in nodes:
            if isinstance(node, ast.Name) and node.id not in bound and node.id != NEW:
                home = next((m for m, names in VOCABULARY.items() if node.id in names), None)
                advice = f"; add `from {home} import {node.id}`" if home is not None else ""
                fix = Fix(f"import `{node.id}`", tuple(ensure_import(self.src, self.tree, home, node.id))) if home is not None else None
                self.reporter.report("S401", node, f"`{node.id}` is not defined{advice}", fix)
                self.module.unsupported.add(node.id)            # reported once is enough

    def _check_order(self) -> None:
        """S402 for names that have no value yet when a top-level statement uses them."""
        for stmt in self.tree.body:
            here = self.src.order(stmt)
            names = (n for expr in _evaluated(stmt) for n in ast.walk(expr) if isinstance(n, ast.Name) and n.id in self.defined)
            for name in names:
                if self.src.order(self.defined[name.id]) >= here:
                    self.report("S402", name, f"`{name.id}` has no value yet when this is evaluated; define it above")
                    self.early |= {n for n, s in self.defined.items() if s is stmt}

    def _new_type(self, name: str, call: ast.Call) -> None:
        self.module.unsupported.add(name)                       # until it is known to be right
        if len(call.args) != 2 or call.keywords or not isinstance(call.args[0], ast.Constant) or call.args[0].value != name:
            self.report("S404", call, f"write `{name} = NewType(\"{name}\", int)`")
            return
        target, refined = self._resolve(call.args[1])
        if isinstance(target, Prim) and target in (INT, STR) and not refined:
            self.module.unsupported.remove(name)
            self.module.newtypes[name] = New(name, target)
        elif target != UNKNOWN:
            self.reporter.later(call.args[1], "`NewType` of other types than `int` and `str`", "define a frozen dataclass with one field")

    # --- classes ------------------------------------------------------------------------------------

    def _declare_class(self, node: ast.ClassDef, classes: list[ast.ClassDef]) -> None:
        bases = [b.id for b in node.bases if isinstance(b, ast.Name)]
        dataclass_options = next((d for d in node.decorator_list if isinstance(d, ast.Call)), None)
        frozen = dataclass_options is not None and any(
            kw.arg == "frozen" and isinstance(kw.value, ast.Constant) and kw.value.value is True
            for kw in dataclass_options.keywords)
        if node.type_params and bases:
            what = "type parameters of an exception class or a capability"
        elif bases == ["Exception"] or len(bases) == 1 and bases[0] in self.module.exceptions:
            above = self.module.exceptions.get(bases[0])
            if above is not None and above.fields is not None:
                self.reporter.later(node, "a subclass of an exception class with fields", "give the base no fields")
            self.module.exceptions[node.name] = ExceptionInfo(node.name, node, () if node.decorator_list else None, bases[0])
            for method in (s for s in node.body if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef))):
                self.reporter.later(method, "methods of exception classes", "write a function that takes the exception")
            classes.append(node)
            return
        elif not bases or [self.module.vocabulary.get(b) for b in bases] == ["ABC"]:
            params = self._type_parameters(node)
            self.module.records[node.name] = RecordInfo(node.name, node, (), not frozen, types=params, params=params)
            classes.append(node)
            return
        elif [self.module.vocabulary.get(b) for b in bases] == ["Enum"]:
            self.module.enums[node.name] = EnumInfo(node.name, node, self._members(node))
            classes.append(node)
            return
        elif [self.module.vocabulary.get(b) for b in bases] == ["Capability", "Protocol"]:
            self.module.capabilities[node.name] = CapabilityInfo(node.name, node)
            classes.append(node)
            return
        else:
            what = "Protocol classes without `Capability`"
        self.module.unsupported.add(node.name)
        self.reporter.later(node, what)

    def _members(self, node: ast.ClassDef) -> dict[str, Member]:
        """The members of an `Enum` class. Two with equal values would be the same object."""
        found: dict[str, Member] = {}
        for stmt in node.body:
            if not isinstance(stmt, ast.Assign) or not isinstance(stmt.targets[0], ast.Name):
                continue
            name = stmt.targets[0].id
            values = [m.value for m in found.values()]
            numbers = [v for v in values if isinstance(v, int)]
            value: int | str | None = int_literal(stmt.value)
            if isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str):
                value = stmt.value.value
            elif isinstance(stmt.value, ast.Call):
                value = max(numbers, default=0) + 1         # `auto()`
            if name.startswith("_") or name in ("name", "value", "mro"):
                self.report("S403", stmt, f"`{name}` has a meaning of its own in an Enum class; use another name")
            elif value is None:
                self.reporter.later(stmt.value, "Enum values other than integer and string literals", "map the members with a function")
            elif name in found:
                self.report("S403", stmt, f"`{node.name}` already has a member `{name}`")
            elif value in values or len({type(v) for v in (*values, value)}) > 1:
                self.report("S405", stmt, "the values of an Enum are different and all `int` or all `str`")
            else:
                found[name] = Member(node.name, name, value)
        if not found:
            self.report("S404", node, "an Enum class needs members")
        return found

    def _collect_fields(self, node: ast.ClassDef) -> None:
        info = self.module.records.get(node.name)
        if info is not None:
            with self.naming(info.type_names):
                self.module.records[node.name] = replace(info, fields=self._fields(node, info.mutable))
        else:
            fields = self._fields(node, False)
            if node.decorator_list or fields:
                self.module.exceptions[node.name] = replace(self.module.exceptions[node.name], fields=fields)

    @contextmanager
    def naming(self, types: Mapping[str, Ty]) -> Generator[None]:
        """What the names of type parameters stand for."""
        saved, self.type_names = self.type_names, types
        try:
            yield
        finally:
            self.type_names = saved

    def _fields(self, node: ast.ClassDef, mutable: bool) -> tuple[ParamInfo, ...]:
        fields: list[ParamInfo] = []
        for stmt in node.body:
            if not isinstance(stmt, ast.AnnAssign) or not isinstance(stmt.target, ast.Name):
                continue
            name = stmt.target.id
            ty = self.value_type(stmt.annotation)
            if not is_value(ty) and not mutable:
                self.report("S407", stmt.annotation, f"the field `{name}` has the mutable type `{show(ty)}`")
                ty = UNKNOWN
            if node.name in self.module.exceptions and name in EXCEPTION_ATTRIBUTES:
                self.report("S403", stmt, f"every exception already has an attribute `{name}`; use another field name")
            if any(isinstance(p, ast.TypeVar) and p.name == name for p in node.type_params):
                self.report("S403", stmt, f"the field `{name}` hides the type parameter `{name}`; use another field name")
            if any(f.name == name for f in fields):
                self.report("S404", stmt, f"the field `{name}` is declared twice")
            if stmt.value is None and any(f.has_default for f in fields):
                self.report("S404", stmt, f"the field `{name}` has no default but follows a field that has one")
            if self.is_field_call(stmt.value):
                stmt.value = self._field_default(stmt.value, ty)
            # A constructor takes over what the object keeps.
            fields.append(ParamInfo(name, ty, "ro" if is_value(ty) else "own", stmt.value is not None))
        return tuple(fields)

    # --- generic classes ----------------------------------------------------------------------------

    def class_for(self, info: RecordInfo, types: tuple[Ty, ...], where: ast.AST) -> Ty:
        """The type `Stack[int]`. Its class is a copy of `Stack`, whose proof covers it."""
        ty = info.ty.of(types)
        known = ty.name in self.module.records
        if len(ty.name) > LONGEST_INSTANCE or not known and sum(r.ty.cls == info.name for r in self.module.records.values()) > MOST_INSTANCES:
            self.reporter.later(where, f"`{info.name}` for a type of this size", "its type arguments must not grow from one use to the next")
            return UNKNOWN
        if not known:
            self.module.records[ty.name] = RecordInfo(ty.name, info.node, (), info.mutable, types=types, params=info.params)
            self._open.append((where, ty.name))
            if self._ready:
                self._finish()
        return ty

    def ensure(self, ty: Ty, where: ast.AST) -> Ty:
        """The type, after the classes in it have been made. Substitution alone makes only their names."""
        def simple(part: Ty) -> Ty:
            if isinstance(part, Record) and part.args and part.name not in self.module.records:
                for arg in part.args:
                    self.ensure(arg, where)
                return self.class_for(self.module.records[part.cls], part.args, where)
            return part

        return rebuilt(ty, simple)

    def _fill(self, name: str) -> list[Message]:
        """Make the fields of a copy of a generic class. Returns what is wrong with them."""
        info = self.module.records[name]
        node = copy.deepcopy(self.module.records[info.ty.cls].node)
        with self.reporter.captured() as wrong, self.naming(info.type_names):
            self.module.records[name] = replace(info, node=node, fields=self._fields(node, info.mutable))
        return wrong

    def _finish(self) -> None:
        self._ready = False                                     # a class can need others, which wait in the same list
        while self._open:
            where, name = self._open.pop()
            in_fields = self._fill(name)
            with self.reporter.captured() as in_methods:
                self._collect_methods(self.module.records[name])
            self.made.append((where, self.module.records[name], in_fields + in_methods))
        self._ready = True

    def _class_arguments(self, ann: ast.Subscript, info: RecordInfo, parts: Sequence[ast.expr]) -> tuple[Ty, bool]:
        resolved = [self._resolve(p) for p in parts]
        if len(parts) != len(info.params):
            self.report("S404", ann, f"`{info.name}` takes {len(info.params)} type argument{'s' if len(info.params) != 1 else ''}, not {len(parts)}")
            return UNKNOWN, False
        if any(refined for _, refined in resolved):
            self.reporter.later(ann, f"refined types as arguments of `{info.name}`", "say it with `all(...)` in the contract")
        types = tuple(ty for ty, _ in resolved)
        if UNKNOWN in types:
            return UNKNOWN, False
        for variable, part, ty in zip(info.params, parts, types, strict=True):
            wrong = unfit(ty, variable, info.name)
            if wrong is not None:
                self.report(wrong[0], part, wrong[1])
                return UNKNOWN, False
        return self.class_for(info, types, ann), False

    def _field_default(self, call: ast.Call, ty: Ty) -> ast.expr | None:
        """`field(default_factory=list)` or `field(default_factory=list[int])` as the expression that makes the value."""
        options = {kw.arg: kw.value for kw in call.keywords}
        factory = options.get("default_factory")
        if call.args or len(options) > 1:
            self.report("S404", call, "`field(...)` takes one of `default` and `default_factory`")
        if factory is None:
            return options.get("default")
        if isinstance(factory, ast.Subscript) and self.value_type(factory) == ty:
            factory = factory.value
        if isinstance(factory, ast.Attribute) and factory.attr == "__init__":
            return ast.copy_location(ast.Call(factory, [], []), call)
        if not isinstance(factory, ast.Name):
            self.report("S404", factory, "a `default_factory` is the name of a class, such as `list`, or the type of the field")
            return ast.copy_location(ast.Constant(None), call)
        made: ast.expr = ast.List([], ast.Load()) if factory.id == "list" else ast.Dict([], []) if factory.id == "dict" \
            else ast.Call(factory, [], [])
        return ast.copy_location(made, call)

    def _collect_methods(self, info: RecordInfo | EnumInfo | CapabilityInfo) -> None:
        for stmt in info.node.body:
            if isinstance(info, CapabilityInfo) and isinstance(stmt, ast.AnnAssign):
                self.report("S404", stmt, "a capability has methods and no fields; its state belongs to the host")
            if not isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            if stmt.name in info.methods or isinstance(info, RecordInfo) and info.field_type(stmt.name) is not None \
                    or isinstance(info, EnumInfo) and stmt.name in (*info.members, "name", "value"):
                self.report("S403", stmt, f"`{info.name}` already has a member `{stmt.name}`")
            with self.naming(info.type_names if isinstance(info, RecordInfo) else {}):
                made = self._signature(stmt, info.ty)
            copied = isinstance(info, RecordInfo) and info.types != info.params
            info.methods[stmt.name] = replace(made, origin=f"{info.node.name}.{stmt.name}") if copied else made

    def _check_finite(self) -> None:
        """An object of `class A` cannot be made if it always needs another one."""
        made: set[str] = set()

        def possible(ty: Ty) -> bool:
            match ty:
                case Record(name):
                    return name in made
                case TupleFix(items):
                    return all(map(possible, items))
                case Union(parts):
                    return any(map(possible, parts))
                case _:
                    return True

        records = self.module.records
        while more := {n for n in records.keys() - made if all(possible(f.ty) for f in records[n].fields)}:
            made |= more
        for name in sorted(n for n in records.keys() - made if n == records[n].ty.cls):
            shown = show(records[name].ty)
            self.report("S404", records[name].node, f"every `{shown}` would contain another one without end; use `{shown} | None` or a "
                                                    f"`tuple[{shown}, ...]`")

    # --- signatures ---------------------------------------------------------------------------------

    def _type_parameters(self, node: FunctionNode | ast.ClassDef | ast.TypeAlias) -> tuple[Var, ...]:
        owner = node.name.id if isinstance(node, ast.TypeAlias) else node.name
        found: list[Var] = []
        for param in node.type_params:
            if not isinstance(param, ast.TypeVar) or getattr(param, "default_value", None) is not None \
                    or param.bound is not None and self._head(param.bound) != "Hashable":
                self.reporter.later(param, "type parameters other than `T` and `T: Hashable`", "take a `Callable` parameter for what the function needs")
            elif param.name in BUILTIN_NAMES or param.name in self.defined:
                self.report("S403", param, f"the type parameter `{param.name}` hides another `{param.name}`")
            if isinstance(param, ast.TypeVar):
                found.append(Var(owner, param.name))
        return tuple(found)

    def instance(self, fn: Function, name: str, types: tuple[Ty, ...]) -> Function:
        """A copy of a generic function for some types."""
        return self._signature(copy.deepcopy(fn.node), None, name, types)

    def _signature(self, node: FunctionNode, owner: Record | Choice | Cap | None, instance: str | None = None, types: tuple[Ty, ...] = ()) -> Function:
        types = types or self._type_parameters(node)
        own = dict(zip([p.name for p in node.type_params if isinstance(p, ast.TypeVar)], types, strict=True))
        with self.naming({**self.type_names, **own}):
            made = self._function(node, owner)
        return replace(made, types=types, name=instance or made.name, origin=node.name if instance is not None else None)

    def _function(self, node: FunctionNode, owner: Record | Choice | Cap | None) -> Function:
        name = node.name if owner is None else f"{owner.name}.{node.name}"
        unsupported = "generic methods" if node.type_params and owner is not None else None
        decorators = decorator_names(node)
        for decorator in decorators:
            if decorator not in SUPPORTED_DECORATORS and (owner is None or decorator not in METHOD_DECORATORS):
                unsupported = f"`@{decorator}`" if decorator not in METHOD_DECORATORS else f"`@{decorator}` on a function"
        is_async = isinstance(node, ast.AsyncFunctionDef)
        lemma, trusted, mutating = "lemma" in decorators, "trusted" in decorators, "mutating" in decorators
        ghost, static = lemma or "ghost" in decorators, "staticmethod" in decorators
        if static and isinstance(owner, Record) and owner.args:
            unsupported = "`@staticmethod` and `@classmethod` in generic classes"
        if any(d in ("property", "staticmethod") for d in decorators[1:]):
            self.report("S138", node, "write `@property`, `@staticmethod` or `@classmethod` above the other decorators")
        if trusted and (lemma or owner is not None):
            unsupported = "a lemma without a proof" if lemma else "`@trusted` methods"
        if trusted and is_async:
            unsupported = "`@trusted` async functions"
        if unsupported is not None:
            self.reporter.later(node, unsupported)
            return Function(name, node, (), UNKNOWN, supported=False)
        args = node.args
        first_default = len(args.posonlyargs) + len(args.args) - len(args.defaults)
        params: list[ParamInfo] = []
        for index, arg in enumerate(args.posonlyargs + args.args):
            if index == 0 and owner is not None and not static:
                if arg.annotation is not None:
                    self.report("S404", arg, f"write `{arg.arg}` without an annotation; `@mutating` says that the method changes its object")
                params.append(ParamInfo(arg.arg, owner, "mut" if mutating else "ro"))
                continue
            ty, mode = self._parameter_type(arg)
            params.append(ParamInfo(arg.arg, ty, mode, index >= first_default,
                                    positional_only=index < len(args.posonlyargs)))
        for arg, default in zip(args.kwonlyargs, args.kw_defaults, strict=True):
            ty, mode = self._parameter_type(arg)
            params.append(ParamInfo(arg.arg, ty, mode, default is not None, keyword_only=True))
        if owner is not None and not static and not args.posonlyargs + args.args:
            self.report("S404", node, "a method needs a `self` parameter")
        if node.returns is None:
            self.report("S404", node, f"`{node.name}` needs a return annotation")
            result: Ty = UNKNOWN
        else:
            result = self.value_type(node.returns)
        if isinstance(owner, Cap):
            self._check_declaration(node, decorators)
            trusted = True                                      # the host implements it
        if trusted:
            shared = [(a.annotation or a, p.ty) for a, p in zip(args.posonlyargs + args.args + args.kwonlyargs, params, strict=True)]
            for where, ty in (*(shared[1:] if isinstance(owner, Cap) else shared), (node.returns or node, result)):
                if ty != UNKNOWN and not is_value(ty):
                    self.report("S427", where, f"`{show(ty)}` is not a value; `{node.name}` could keep or change it unseen")
        if lemma and result not in (NONE, UNKNOWN):
            self.report("S424", node, "a lemma returns None")
        if ghost and (is_async or any(p.mode != "ro" or isinstance(p.ty, Cap) for p in params)):
            self.report("S424", node, "a ghost function is not async and has no Mut, Own or capability parameter")
        if static and (mutating or "invariant" in decorators):
            self.report("S424", node, "a static method has no `self`, so it is neither `@mutating` nor an invariant")
        attribute = "property" in decorators
        if attribute and (mutating or is_async or lemma or "invariant" in decorators or len(params) != 1):
            self.report("S424", node, "a property takes only `self`; it is no `@mutating` method, invariant, lemma or async function")
        if mutating and (isinstance(owner, Choice) or isinstance(owner, Record) and not owner.mutable):
            self.report("S414", node, f"`{owner.name}` is immutable, so no method can change it; return "
                                         f"{'another member' if isinstance(owner, Choice) else '`replace(self, ...)`'}")
        if (count := SPECIAL_METHODS.get(node.name)) is not None:
            want = SPECIAL_RESULTS.get(node.name, result)
            if len(params) != count + 1 or any(p.mode != "ro" or p.has_default or p.keyword_only for p in params) or result != want \
                    or static or attribute or ghost or is_async or "invariant" in decorators:
                more = f" and {'one more parameter' if count else 'nothing else'}"
                returns = f"; it returns `{show(want)}`" if node.name in SPECIAL_RESULTS else ""
                self.report("S404", node, f"`{node.name}` is a method that takes `self`{more}, and changes nothing{returns}")
        block = contract_block(node)
        if "invariant" in decorators and (isinstance(owner, Choice) or mutating or ghost or is_async or len(params) != 1 or result != BOOL or block is not None):
            self.report("S424", node, "a class invariant belongs to a class with fields, takes only `self`, returns `bool`, and has no contract")
        clauses = {s.value.func.id for s in block.body if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
                   and isinstance(s.value.func, ast.Name)} if block is not None else set[str]()
        refined = any(self._is_refined(a) for a in args.posonlyargs + args.args + args.kwonlyargs)
        return Function(name, node, tuple(params), result, ghost, lemma, trusted, "raises" in clauses, "requires" in clauses or refined,
                        "invariant" in decorators, is_async, static, attribute)

    def _check_declaration(self, node: FunctionNode, decorators: Sequence[str]) -> None:
        """A method of a capability has a contract, and a body that never runs."""
        if [d for d in decorators if d != "mutating"]:
            self.report("S424", node, "a method of a capability can only be `@mutating`")
        body = body_after_docstring(node.body)
        rest = body[1:] if contract_block(node) is not None else body
        match rest:
            case [] | [ast.Raise(exc=ast.Name(id="NotImplementedError"))] | [ast.Expr(value=ast.Constant(value=EllipsisType()))]:
                pass
            case _:
                self.report("S404", node, f"the host implements `{node.name}`; here its body is a contract and `raise NotImplementedError`")

    def _is_refined(self, arg: ast.arg) -> bool:
        """Whether a parameter annotation restricts the values of its type, directly or through an alias."""
        return arg.annotation is not None and any(
            isinstance(n, ast.Name) and (self._head(n) in REFINING or self._aliases.get(n.id, (UNKNOWN, False))[1])
            for n in ast.walk(arg.annotation))

    def _parameter_type(self, arg: ast.arg) -> tuple[Ty, Mode]:
        ann = arg.annotation
        if ann is None:
            self.report("S404", arg, f"the parameter `{arg.arg}` needs an annotation")
            return UNKNOWN, "ro"
        capability = self._capability(ann)
        if capability is not None:
            return capability, "ro"
        head = self._head(ann)
        if not isinstance(ann, ast.Subscript) or head not in PARAMETER_TYPES:
            return self.value_type(ann), "ro"
        capability = self._capability(ann.slice)
        if capability is not None and head == "Mut":
            return capability, "mut"
        if head in ("Mut", "Own"):
            ty = self.value_type(ann.slice)
            if is_value(ty) and ty != UNKNOWN:
                self.report("S406", ann, f"`{head}[{show(ty)}]`: `{show(ty)}` is immutable, so there is nothing to "
                                         f"{'change in place' if head == 'Mut' else 'hand over'}")
            return ty, "mut" if head == "Mut" else "own"
        if head == "Callable":
            return self._callable(ann), "ro"
        return self._view(ann, head), "ro"

    def _view(self, ann: ast.Subscript, head: str) -> Ty:
        """`Sequence[T]` or `Mapping[K, V]`"""
        parts = ann.slice.elts if isinstance(ann.slice, ast.Tuple) else [ann.slice]
        types = [self.value_type(p) for p in parts]
        if len(types) != (1 if head == "Sequence" else 2):
            self.report("S404", ann, f"`{ast.unparse(ann)}` has the wrong number of type arguments")
            return UNKNOWN
        if head == "Sequence":
            return SeqView(types[0])
        return MapView(self._key(types[0], parts[0]), types[1])

    def constant_type(self, ann: ast.expr) -> Ty | None:
        """The type of a constant of the module. None: the annotation leaves it open."""
        head = self._head(ann)
        if head == "Final":
            return self.constant_type(ann.slice) if isinstance(ann, ast.Subscript) else None
        if isinstance(ann, ast.Subscript) and head in ("Sequence", "Mapping"):
            return self._view(ann, head)
        return self.value_type(ann)

    def _capability(self, ann: ast.expr) -> Cap | None:
        info = self.module.capabilities.get(ann.id) if isinstance(ann, ast.Name) else None
        return info.ty if info is not None else None

    def _callable(self, ann: ast.Subscript) -> Ty:
        parts = ann.slice.elts if isinstance(ann.slice, ast.Tuple) else []
        if len(parts) != 2 or not isinstance(parts[0], ast.List):
            self.report("S404", ann, "write `Callable[[A, B], R]`")
            return UNKNOWN
        return Fn(tuple(self.value_type(p) for p in parts[0].elts), self.value_type(parts[1]))

    # --- annotations --------------------------------------------------------------------------------

    def _head(self, ann: ast.expr) -> str:
        """The vocabulary name an annotation starts with, or an empty string."""
        target = ann.value if isinstance(ann, ast.Subscript) else ann
        if not isinstance(target, ast.Name):
            return ""
        return self.module.vocabulary.get(target.id, target.id)

    def is_field_call(self, expr: ast.expr | None) -> TypeIs[ast.Call]:
        return isinstance(expr, ast.Call) and self._head(expr.func) == "field"

    def value_type(self, ann: ast.expr) -> Ty:
        return self._resolve(ann)[0]

    def quantified_type(self, ann: ast.expr) -> Ty:
        """The type over whose values `forall` and `exists` go."""
        ty, refined = self._resolve(ann)
        if any(isinstance(n, ast.Name) and n.id in self.type_names for n in ast.walk(ann)) or not _has_all_values(ty):
            self.reporter.later(ann, "`forall` over a type parameter, functions or capabilities")
            return UNKNOWN
        if refined:
            self.report("S424", ann, f"`{ast.unparse(ann)}` restricts the values; name the type alone and put the condition into the claim, as in "
                                     "`forall(int, lambda n: implies(n >= 0, ...))`")
            return UNKNOWN
        return ty

    def _resolve(self, ann: ast.expr) -> tuple[Ty, bool]:
        """The type an annotation denotes, and whether it carries a refinement."""
        match ann:
            case ast.Constant(value=None):
                return NONE, False
            case ast.BinOp(op=ast.BitOr()):
                return self._union(ann)
            case ast.Name():
                return self._named(ann)
            case ast.Subscript():
                spelled = self._spelled(ann)
                return self._resolve(spelled) if isinstance(spelled, ast.BinOp) else self._generic(ann)
            case ast.Constant(value=str()):
                self.report("S404", ann, "write the annotation without quotes")
            case _:
                self.report("S404", ann, f"`{ast.unparse(ann)}` is not a type")
        return UNKNOWN, False

    def _union(self, ann: ast.BinOp) -> tuple[Ty, bool]:
        left, left_refined = self._resolve(ann.left)
        right, right_refined = self._resolve(ann.right)
        parts = members(left) + members(right)
        distinct = members(union(parts))
        clash = indistinguishable(distinct)
        queue = next((p for p in distinct if isinstance(p, DequeOf)), None)
        if queue is not None and any(isinstance(p, ListOf) for p in distinct):
            self.report("S405", ann, f"a value is a list or a deque, not one of the two; use `{show(queue)}`")
            return UNKNOWN, False
        if clash is not None:
            first, second = clash
            classes = {runtime_class(first), runtime_class(second)}
            reason = "bool is a subclass of int" if classes == {"int", "bool"} else "`{1} == frozenset({1})`" if classes == {"set", "frozenset"} \
                else f"`{show(first if isinstance(first, Var) else second)}` can stand for any type" if Var in (type(first), type(second)) \
                else f"both are `{runtime_class(first)}` objects"
            self.report("S405", ann, f"`{show(first)}` and `{show(second)}` cannot be told apart at run time: {reason}")
            return UNKNOWN, False
        refined = {t for part in self._alternatives(ann) for ty, bound in (self._resolve(part),) if bound for t in members(ty)}
        twice = next((t for t in members(left) if t in members(right) and t in refined), None)
        if twice is not None:
            self.report("S405", ann, f"two members are `{show(twice)}`, and a condition on one of them; write a single type, "
                                     f"and say the rest with `requires` or `ensures`")
            return UNKNOWN, False
        return union(parts), left_refined or right_refined

    def _spelled(self, ann: ast.expr) -> ast.expr:
        """`Optional[X]` and `Union[X, Y]` with `|`."""
        head = self._head(ann)
        if not isinstance(ann, ast.Subscript) or head not in ("Optional", "Union"):
            return ann
        parts = ann.slice.elts if isinstance(ann.slice, ast.Tuple) else [ann.slice]
        if head == "Optional":
            parts = [ann.slice, ast.copy_location(ast.Constant(None), ann)]
        made = parts[0]
        for part in parts[1:]:
            made = ast.copy_location(ast.BinOp(made, ast.BitOr(), part), ann)
        return made

    def _alternatives(self, ann: ast.expr) -> list[ast.expr]:
        """The members of a union as they are written, also behind aliases."""
        while isinstance(ann, ast.Name) and self._aliases.get(ann.id, (UNKNOWN, False))[0] != UNKNOWN:
            ann = self._alias_nodes[ann.id].value
        ann = self._spelled(ann)
        return [*self._alternatives(ann.left), *self._alternatives(ann.right)] if isinstance(ann, ast.BinOp) else [ann]

    def _named(self, ann: ast.Name) -> tuple[Ty, bool]:
        name = ann.id
        module = self.module
        if name in self.type_names:
            return self.type_names[name], False
        if name in self._alias_nodes:
            params = self._alias_nodes[name].type_params
            if params and name not in self._resolving:
                self._needs_arguments(ann, name, len(params))
                return UNKNOWN, False
            return self._alias(name, ann)
        if name in module.records:
            info = module.records[name]
            if info.params:
                self._needs_arguments(ann, name, len(info.params))
                return UNKNOWN, False
            return info.ty, False
        if name in module.enums:
            return module.enums[name].ty, False
        if name in module.newtypes:
            return module.newtypes[name], False
        if name in module.unsupported:
            return UNKNOWN, False
        if name in module.capabilities:
            self.report("S406", ann, f"the capability `{name}` can only be passed on: it is the whole annotation of a parameter, or `Mut[{name}]`")
            return UNKNOWN, False
        if name in module.exceptions:
            self.report("S404", ann, f"`{name}` is an exception class; exceptions are raised, not passed around")
            return UNKNOWN, False
        head = self._head(ann)
        plain = {"int": INT, "bool": BOOL, "str": STR}.get(head)
        if plain is not None:
            return plain, False
        if head in UNSUPPORTED_TYPES:
            self.reporter.later(ann, f"`{head}`")
        elif head in _EXAMPLES:
            example = _EXAMPLES[head]
            self.report("S404", ann, f"`{head}` needs type arguments, such as `{example}`")
        elif head in PARAMETER_TYPES:
            self.report("S406", ann, f"`{head}` is only for the outermost level of a parameter annotation")
        else:
            self.report("S404", ann, f"`{name}` is not a type")
        return UNKNOWN, False

    def _needs_arguments(self, ann: ast.expr, name: str, count: int) -> None:
        example = ", ".join(["int", "str", "bool"][i % 3] for i in range(count))
        self.report("S404", ann, f"`{name}` needs {'one type argument' if count == 1 else f'{count} type arguments'}, such as `{name}[{example}]`")

    def _alias(self, name: str, use: ast.AST | None = None) -> tuple[Ty, bool]:
        if name in self._aliases:
            return self._aliases[name]
        node = self._alias_nodes[name]
        if name in self._resolving:
            self.report("S404", use or node, f"the type alias `{name}` refers to itself; use a frozen dataclass for "
                                             f"recursive data")
            return UNKNOWN, False
        self._resolving.append(name)
        with self.naming({v.name: v for v in self._type_parameters(node)}):
            self._aliases[name] = self._resolve(node.value)
        self._resolving.pop()
        return self._aliases[name]

    def _key(self, ty: Ty, node: ast.expr, what: str = "a dictionary key") -> Ty:
        if is_value(ty):
            return ty
        self.report("S407", node, f"{what} cannot have the mutable type `{show(ty)}`")
        return UNKNOWN

    def _generic(self, ann: ast.Subscript) -> tuple[Ty, bool]:
        head = self._head(ann)
        parts = ann.slice.elts if isinstance(ann.slice, ast.Tuple) else [ann.slice]
        if head == "Annotated":
            return self._annotated(ann, parts)
        if head == "Literal":
            return self._literal(ann, parts)
        if head in UNSUPPORTED_TYPES:
            self.reporter.later(ann, f"`{head}`")
            return UNKNOWN, False
        if head in PARAMETER_TYPES:
            self.report("S406", ann, f"`{head}[...]` is only for the outermost level of a parameter annotation")
            return UNKNOWN, False
        if head == "tuple":
            return self._tuple(ann, parts)
        name = ann.value.id if isinstance(ann.value, ast.Name) else ""
        if name in self._alias_nodes and name not in self.type_names:   # the ones that fit are written out by now
            alias = self._alias_nodes[name]
            if name in self._resolving:
                return self._alias(name, ann)
            count = len(ann.slice.elts) if isinstance(ann.slice, ast.Tuple) else 1
            if alias.type_params and count != len(alias.type_params):
                self._needs_arguments(ann, name, len(alias.type_params))
            else:
                self.report("S404", ann, f"`{ast.unparse(ann)}` leads back to itself; use a frozen dataclass for recursive data" if alias.type_params else f"`{name}` takes no type arguments")
            return UNKNOWN, False
        info = self.module.records.get(name)
        if info is not None and info.params:
            return self._class_arguments(ann, info, parts)
        filling = head == "defaultdict"
        if not (head in _EXAMPLES or head in ("defaultdict", "deque")) or len(parts) != (2 if head == "dict" or filling else 1):
            self.report("S404", ann, f"`{ast.unparse(ann)}` is not a type")
            return UNKNOWN, False
        resolved = [self._resolve(p) for p in parts]
        if any(refined for _, refined in resolved):
            self.reporter.later(ann, f"refined element types inside `{head}`", "use a tuple, or say it with `all(...)` in the contract")
        if head == "list":
            return ListOf(resolved[0][0]), False
        if head == "deque":
            return DequeOf(resolved[0][0]), False
        if head in ("set", "frozenset"):
            return SetOf(self._key(resolved[0][0], parts[0], "an element of a set"), head == "frozenset"), False
        made = DictOf(self._key(resolved[0][0], parts[0]), resolved[1][0], filling)
        if filling and made.value != UNKNOWN and factory(made.value) is None:
            self.report("S404", parts[1], f"a `defaultdict` has values of type `int`, `bool`, `str`, `list`, `dict` or `set`, not `{show(made.value)}`; "
                                          f"use a `dict` and `if k not in d: d[k] = ...`")
            return UNKNOWN, False
        return made, False

    def _tuple(self, ann: ast.Subscript, parts: list[ast.expr]) -> tuple[Ty, bool]:
        if len(parts) == 2 and isinstance(parts[1], ast.Constant) and parts[1].value is Ellipsis:
            elem, refined = self._resolve(parts[0])
            return TupleOf(elem), refined
        if not parts:
            self.report("S404", ann, "write the empty tuple as `tuple[T, ...]`")
            return UNKNOWN, False
        resolved = [self._resolve(p) for p in parts]
        return TupleFix(tuple(t for t, _ in resolved)), any(refined for _, refined in resolved)

    def _literal(self, ann: ast.Subscript, parts: list[ast.expr]) -> tuple[Ty, bool]:
        """A type whose values are listed. That a value is one of them is a refinement."""
        values = [literal_value(p) for p in parts]
        kinds = {type(v) for v in values}
        if kinds not in ({int}, {str}) or len({*values}) < len(values):
            self.report("S404", ann, "`Literal[...]` lists different values that are all `int` or all `str`; write `| None` outside")
            return UNKNOWN, False
        return (STR if kinds == {str} else INT), True

    def _annotated(self, ann: ast.Subscript, parts: list[ast.expr]) -> tuple[Ty, bool]:
        base = self._resolve(parts[0])[0]
        for bound in parts[1:]:
            name = self._head(bound.func) if isinstance(bound, ast.Call) else ""
            if name not in INT_BOUNDS | LENGTH_BOUNDS:
                self.reporter.later(bound, f"the refinement `{ast.unparse(bound)}`", "say it with `requires` or `ensures`")
                continue
            assert isinstance(bound, ast.Call)
            if len(bound.args) != 1 or bound.keywords or not _is_int_constant(bound.args[0]):
                self.report("S404", bound, f"`{name}` takes one integer constant")
            else:
                self.limits += [n for n in ast.walk(bound.args[0]) if isinstance(n, ast.Name)]
            sized = base == STR or isinstance(base, (ListOf, DequeOf, DictOf, SetOf, TupleOf))
            if base != UNKNOWN and (base != INT if name in INT_BOUNDS else not sized):
                self.report("S404", bound, f"`{name}` does not apply to `{show(base)}`")
        if isinstance(base, Union):
            self.report("S404", ann, "refine the members of a union, not the union")
        return base, True


def unfit(ty: Ty, variable: Var, name: str) -> tuple[str, str] | None:
    """Why a type cannot stand for a type parameter of a function or a class: the code and the message."""
    if not is_value(ty):
        return "S407", f"`{variable.name}` of `{name}` stands for immutable values, and `{show(ty)}` is mutable"
    if NONE in members(ty):
        return "S405", f"`{variable.name}` of `{name}` cannot include None: `{name}` could not tell it from a None of its own"
    clash = indistinguishable(members(ty))
    if clash is not None:
        return "S405", f"`{variable.name}` of `{name}` would include `{show(clash[0])}` and `{show(clash[1])}`, " \
                       f"which cannot be told apart at run time"
    return None


def defaults_of(fn: Function) -> dict[str, ast.expr]:
    args = fn.node.args
    positional = args.posonlyargs + args.args
    found = dict(zip((a.arg for a in positional[len(positional) - len(args.defaults):]), args.defaults, strict=True))
    return found | {a.arg: d for a, d in zip(args.kwonlyargs, args.kw_defaults, strict=True) if d is not None}


def field_defaults(node: ast.ClassDef) -> dict[str, ast.expr]:
    return {s.target.id: s.value for s in node.body
            if isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name) and s.value is not None}


def int_literal(expr: ast.expr) -> int | None:
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        inner = int_literal(expr.operand)
        return None if inner is None else -inner
    return expr.value if isinstance(expr, ast.Constant) and type(expr.value) is int else None


def literal_value(expr: ast.expr) -> int | str | None:
    return expr.value if isinstance(expr, ast.Constant) and isinstance(expr.value, str) else int_literal(expr)


def _is_int_constant(expr: ast.expr) -> bool:
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        expr = expr.operand
    return isinstance(expr, ast.Name) or (isinstance(expr, ast.Constant) and type(expr.value) is int)
