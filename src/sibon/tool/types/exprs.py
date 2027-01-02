"""Expression rules: inference, checking against an expected type, narrowing and calls."""
from __future__ import annotations

import ast
import copy
from collections.abc import Callable, Collection, Generator, Iterable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import replace
from typing import Any

from sibon.tool.diag import Edit, Fix
from sibon.tool.source import SourceFile
from sibon.tool.surface import formats
from sibon.tool.surface.inherit import is_family
from sibon.tool.surface.plain import NEW
from sibon.tool.surface.names import BUILTIN_NAMES, CHANGING, SPECIAL_OPERATORS
from sibon.tool.types import table
from sibon.tool.types.flow import BELOW, Path, State, join
from sibon.tool.types.escapes import Caught, Exits, Tries
from sibon.tool.types.starts import Starts
from sibon.tool.types.symbols import (
    LONGEST_INSTANCE, UNSUPPORTED_TYPES, Collector, Function, Message, ParamInfo, RecordInfo, Reporter, calls_info, defaults_of,
    field_defaults, int_literal, record_of_calls, unfit,
)
from sibon.tool.types.ty import (
    BOOL, INT, NEVER, NONE, STR, UNKNOWN, Cap, Choice, DequeOf, DictOf, Exc, Fn, ListOf, MapView, Member, Never, Record, SeqView, SetOf,
    Solution, TupleFix, TupleOf, Ty, Union, Unknown, Var, begins, confusable, element, factory, fits_argument, has_equality, instance_name, is_ordered,
    is_subtype, is_value, members, parameters, plain, runtime_class, same, show, substitute, unfilled, union, without,
)

_ATOMS = (ast.Name, ast.Attribute, ast.Subscript, ast.Call, ast.Constant)
_DISPLAYS = (ast.List, ast.Tuple, ast.Dict, ast.Set, ast.ListComp, ast.DictComp, ast.SetComp)
_ARITHMETIC = (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.Pow)
_BITWISE = (ast.BitAnd, ast.BitOr, ast.BitXor, ast.LShift, ast.RShift)
_SET_OPERATORS = (ast.BitOr, ast.BitAnd, ast.Sub, ast.BitXor)
_CONTAINERS: dict[str, type[ListOf | DequeOf | TupleOf | DictOf | SetOf]] = {
    "list": ListOf, "deque": DequeOf, "tuple": TupleOf, "dict": DictOf, "set": SetOf, "frozenset": SetOf,
}
_LITERAL_CLASSES = frozenset({"int", "bool", "str", "tuple", "list", "dict", "set", "frozenset"})


def is_none(expr: ast.expr) -> bool:
    return isinstance(expr, ast.Constant) and expr.value is None


def _is_display(expr: ast.expr) -> bool:
    if isinstance(expr, ast.IfExp):
        return _is_display(expr.body) and _is_display(expr.orelse)
    return isinstance(expr, _DISPLAYS)


def is_empty(expr: ast.expr) -> bool:
    """`[]`, `()`, `{}`, `set()` or `deque()`"""
    return isinstance(expr, (ast.List, ast.Tuple)) and not expr.elts or isinstance(expr, ast.Dict) and not expr.values \
        or isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id in ("set", "deque") and not (expr.args or expr.keywords)


def _is_condition(expr: ast.expr) -> bool:
    """Whether the form of the expression says that it is a `bool`."""
    return isinstance(expr, ast.Compare) or isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not) \
        or isinstance(expr, ast.BoolOp) and all(map(_is_condition, expr.values)) \
        or isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id == "isinstance"


def is_a(receiver: ast.expr, ty: Ty) -> ast.expr:
    return ast.Call(ast.Name("isinstance", ast.Load()), [copy.deepcopy(receiver), ast.Name(runtime_class(ty), ast.Load())], [])


def placed(tree: ast.AST, at: ast.expr | ast.stmt) -> None:
    """Give the generated nodes of `tree` a position."""
    for node in ast.walk(tree):
        if isinstance(node, (ast.expr, ast.stmt)) and not hasattr(node, "lineno"):
            ast.copy_location(node, at)


class Expressions:
    """Types of expressions in the current function and flow state."""

    def __init__(self, src: SourceFile, collector: Collector, reporter: Reporter) -> None:
        self.src = src
        self.annotations = collector
        self.module = collector.module
        self.reporter = reporter
        self.expr_types: dict[ast.expr, Ty] = {}
        self.unbounded: dict[str, ast.Call] = {}                # a `forall` or `exists` of a function
        self.meant: dict[ast.AST, ast.AST] = {}                     # what properties and operators on objects of a class stand for
        self.tests: dict[ast.AST, ast.AST] = {}                     # what a value stands for as a condition
        self.settled: dict[ast.expr, Ty] = {}                       # types of expressions that have just been checked
        self.kept = 0                                               # how many values of expressions have got a name
        self.capture_types: dict[ast.MatchAs, Ty] = {}
        self.calls: dict[str, set[str]] = {}                        # call graph, including mentions as a value
        self.exits: dict[str, Exits] = {}
        self.quiet: list[tuple[str, ast.expr, str, str]] = []       # functions that must not raise, and what to report if they do
        self.failing: dict[ast.expr, tuple[str, ast.Lambda]] = {}   # functions as values, and lambdas to take for those that can raise
        self.first: dict[ast.Call, bool] = {}                       # calls that can change an object, see `_evaluated_first`
        self.lent = frozenset[str]()                                # the parameters that the function can only read
        self.filled: set[ast.expr] = set()                          # `d[k]` of a `defaultdict`, after a statement that adds the key
        self.known_keys: list[tuple[str, Path, int]] = []           # what loops over a dictionary bind, the dictionary, and the scope
        self.like_sets: set[ast.expr] = set()                       # calls of `.keys()` that a set operator takes
        self.complete: set[ast.Call] = set()                        # calls that make the object at the end of an `__init__`
        self.awaited: set[ast.Call] = set()                         # calls whose coroutine is run at once
        self.mentions: list[tuple[str, str, ast.expr]] = []         # (function, function used as a value, where)
        self.instances: list[tuple[ast.AST, Function, list[Message]]] = []      # calls, and instances to check
        self.misfits: list[tuple[ast.AST, str, str]] = []                       # calls, and what is wrong with the instance
        self.starts = Starts({}, {})                                # variables that start empty
        self.enter_function("<module>", ())

    def enter_function(self, name: str, params: Sequence[ParamInfo], local_names: frozenset[str] = frozenset()) -> None:
        self.function_name = name
        self.modes = {p.name: p.mode for p in params}
        self.declared: dict[str, Ty] = {p.name: p.ty for p in params}
        self.local_names = local_names | frozenset(self.declared)
        self.state = State(frozenset(self.declared))
        self.entry_state = self.state
        self.scopes: list[dict[str, Ty | None]] = []
        self.iterated: list[ast.expr] = []                          # what the enclosing `for` loops iterate over
        self.unset: frozenset[str] = frozenset()                    # loop variables that the invariant being checked cannot name
        self.ghost = False
        self.old_allowed = False
        self.in_old = False
        self.in_postcondition = False
        self.in_finally = False
        self.tries: Tries = ()
        self.handling: list[Caught] = []

    @property
    def own_exits(self) -> Exits:
        return self.exits.setdefault(self.function_name, Exits())

    def may_raise(self, called: str, child: bool = False) -> None:
        """A call. In a lambda or a comprehension it must not raise, unless it is a child of `gather_all`."""
        if not self.ghost and (child or not self.scopes):
            self.own_exits.called.add((called, self.tries))

    def report(self, code: str, node: ast.AST, message: str, fix: Fix | None = None) -> None:
        self.reporter.report(code, node, message, fix)

    def text(self, node: ast.expr) -> str:
        return self.src.segment(node)

    def wrap(self, node: ast.expr, before: str, after: str, description: str, atom: bool = False) -> Fix:
        """A fix that surrounds an expression. With `atom`, a compound expression gets parentheses first."""
        start, end = self.src.node_range(node)
        if atom and not isinstance(node, _ATOMS):
            before, after = before + "(", ")" + after
        edits = [Edit(start, start, before)] if before else []
        return Fix(description, (*edits, Edit(end, end, after)))

    # --- scopes and states --------------------------------------------------------------------------

    @contextmanager
    def under(self, state: State | None) -> Generator[None]:
        """Check an operand in the state established by an earlier one."""
        saved = self.state
        if state is not None:
            self.state = state
        try:
            yield
        finally:
            self.state = saved

    @contextmanager
    def scope(self, names: dict[str, Ty | None]) -> Generator[None]:
        """Names bound by a lambda or a comprehension. None marks a name that a later clause will bind."""
        with self.under(self.state.forget(names)):
            self.scopes.append(names)
            try:
                yield
            finally:
                self.scopes.pop()

    @contextmanager
    def comprehension(self, generators: Sequence[ast.comprehension], ordered: bool = True) -> Generator[None]:
        if not generators:
            yield
            return
        first, *rest = generators
        names = self.bind_target(first.target, self.iterable(first.iter, ordered))
        later: dict[str, Ty | None] = {}
        for name in (n for g in rest for n in ast.walk(g.target) if isinstance(n, ast.Name) and n.id != "_"):
            if name.id in names:
                self.report("S403", name, f"`{name.id}` is bound twice by one comprehension")
            else:
                later[name.id] = None
        with self.scope({**names, **later}), self.keys_known(first.target, first.iter):
            for test in first.ifs:
                holds, _ = self.condition(test)
                self.state = holds or self.state
            with self.comprehension(rest, ordered):
                yield

    def bind_target(self, target: ast.expr, ty: Ty) -> dict[str, Ty]:
        """The names a target binds when it receives a value of type `ty`."""
        match target:
            case ast.Name(id="_"):
                return {}
            case ast.Name(id=name):
                self.expr_types[target] = ty
                return {name: ty}
            case ast.Tuple(elts=elts):
                parts = self.split(target, ty, len(elts))
                bound: dict[str, Ty] = {}
                for elt, part in zip(elts, parts, strict=True):
                    for name, part_ty in self.bind_target(elt, part).items():
                        if name in bound:
                            self.report("S403", elt, f"`{name}` is bound twice by one target")
                        bound[name] = part_ty
                return bound
            case _:
                self.report("S410", target, "only names and tuples of names can be bound here")
                return {}

    def split(self, node: ast.expr, ty: Ty, count: int) -> tuple[Ty, ...]:
        """The component types when `ty` is unpacked into `count` targets."""
        if isinstance(ty, TupleFix) and len(ty.items) == count:
            return ty.items
        if isinstance(ty, TupleFix):
            self.report("S410", node, f"`{show(ty)}` has {len(ty.items)} components, not {count}")
        elif not isinstance(ty, Unknown):
            self.report("S410", node, f"cannot unpack `{show(ty)}` into {count} names here: only a tuple with a fixed "
                                      f"number of components can be unpacked; use indices")
        return (UNKNOWN,) * count

    def path(self, expr: ast.expr) -> Path | None:
        """The narrowing path an expression denotes: a local name followed by record fields."""
        if isinstance(expr, ast.Name):
            return (expr.id,) if self.is_variable(expr.id) else None
        if isinstance(expr, ast.NamedExpr):
            return self.path(expr.target)
        if isinstance(expr, ast.Attribute) and expr not in self.meant:
            base = self.path(expr.value)
            return None if base is None else (*base, expr.attr)
        return None

    def is_variable(self, name: str) -> bool:
        return name in self.local_names or any(name in scope for scope in self.scopes)

    def is_builtin(self, name: str) -> bool:
        """Whether a name in call position is a builtin operation."""
        if self.is_variable(name) or name in self.module.functions or name in self.module.records:
            return False
        return self.module.vocabulary.get(name, name if name in BUILTIN_NAMES else "") in table.FUNCTIONS

    # --- inference ----------------------------------------------------------------------------------

    def infer(self, expr: ast.expr) -> Ty:
        ty = self.settled.pop(expr, None) or self._infer(expr)
        self.expr_types[expr] = ty
        return ty

    def _infer(self, expr: ast.expr) -> Ty:
        match expr:
            case ast.Constant():
                return self._constant(expr)
            case ast.Name():
                return self._name(expr)
            case ast.Attribute():
                return self._attribute(expr)
            case ast.Subscript():
                return self._subscript(expr)
            case ast.Call():
                return self.call(expr)
            case ast.Await(value=ast.Call() as child):
                return self._run(child)
            case ast.BinOp():
                return self._binary(expr)
            case ast.BoolOp() if (made := self._operands(expr)) is not None:
                return self.infer(made)
            case ast.UnaryOp(op=ast.Not()) | ast.BoolOp() | ast.Compare():
                self.condition(expr, is_test=False)
                operands = expr.values if isinstance(expr, ast.BoolOp) else ()
                return BOOL if all(same(self.expr_types.get(e, BOOL), BOOL) for e in operands) else UNKNOWN
            case ast.NamedExpr():                                  # only from `_once`
                self.declared[expr.target.id] = self.expr_types[expr.target] = ty = self.infer(expr.value)
                self.local_names |= {expr.target.id}
                self.state = self.state.bind((expr.target.id,))
                return ty
            case ast.UnaryOp():
                return self._sign(expr)
            case ast.IfExp():
                return self._conditional(expr)
            case ast.JoinedStr():
                return self._fstring(expr)
            case ast.List() | ast.Tuple() | ast.Set() | ast.Dict() if (made := self._spread(expr)) is not None:
                return self.infer(made)
            case ast.Tuple(elts=elts):
                return TupleFix(tuple(self.storable(e, self.infer(e)) for e in elts)) if elts else self._empty(expr)
            case ast.List(elts=elts):
                if not elts:
                    return self._empty(expr)
                return ListOf(self.common(expr, [self.storable(e, self.infer(e)) for e in elts]))
            case ast.Dict():
                return self._dict(expr)
            case ast.ListComp():
                with self.comprehension(expr.generators):
                    return ListOf(self.storable(expr.elt, self.infer(expr.elt)))
            case ast.DictComp(value=ast.expr() as value):
                with self.comprehension(expr.generators):
                    key = self.key(expr.key, self.infer(expr.key))
                    return DictOf(key, self.storable(value, self.infer(value)))
            case ast.Set(elts=elts):
                return SetOf(self.common(expr, [self.key(e, self.infer(e), "an element of a set") for e in elts]))
            case ast.SetComp():
                with self.comprehension(expr.generators, ordered=False):
                    return SetOf(self.key(expr.elt, self.infer(expr.elt), "an element of a set"))
            case ast.Lambda():
                self.report("S417", expr, "a lambda can only be passed to a `Callable` parameter or as `key=`")
            case ast.GeneratorExp():
                self.report("S410", expr, "a generator expression is not a value; use a list or tuple")
            case _:
                self.reporter.later(expr, f"`{type(expr).__name__}` expressions")
        return UNKNOWN

    def _constant(self, expr: ast.Constant) -> Ty:
        match expr.value:
            case bool():
                return BOOL
            case int():
                return INT
            case str():
                return STR
            case None:
                return NONE
            case bytes():
                self.reporter.later(expr, "`bytes`")
            case _:
                self.report("S410", expr, f"`{self.text(expr)}` is not a value of the subset")
        return UNKNOWN

    def _empty(self, expr: ast.expr) -> Ty:
        text = self.text(expr)
        example = {"[]": "list[int]", "{}": "dict[str, int]", "set()": "set[int]", "frozenset()": "frozenset[int]", "deque()": "deque[int]"}.get(
            text, "tuple[int, ...]")
        self.report("C408", expr, f"the element type of `{text}` is not known here; annotate the variable, such as "
                                  f"`xs: {example} = {text}`")
        return UNKNOWN

    def _conditional(self, expr: ast.IfExp) -> Ty:
        holds, fails = self.condition(expr.test)
        branches = [(expr.body, holds), (expr.orelse, fails)]
        if is_empty(expr.body):
            branches.reverse()
        (first, when), (second, otherwise) = branches
        with self.under(when):
            ty = self.infer(first)
        with self.under(otherwise):
            if is_empty(second) and isinstance(ty, (ListOf, DequeOf, TupleOf, DictOf, SetOf)):     # `[]` takes its type from the other branch
                self.check(second, ty)
                return ty
            return self.common(expr, (ty, self.infer(second)))

    def common(self, node: ast.AST, types: Sequence[Ty]) -> Ty:
        """One type for values that may take several forms: equal types, or an optional."""
        merged = union(types)
        parts = members(merged)
        widest = next((t for t in types if all(is_subtype(u, t) for u in types)), None)
        if widest is not None:
            return widest
        if len(parts) == 2 and NONE in parts:
            return merged
        self.report("S410", node, f"the parts have different types: {', '.join(f'`{show(t)}`' for t in parts)}")
        return UNKNOWN

    def storable(self, node: ast.expr, ty: Ty) -> Ty:
        """Reject values that may not be put into a variable or a container."""
        if isinstance(ty, (SeqView, MapView)):
            copy = "tuple" if isinstance(ty, SeqView) else "dict"
            self.report("S406", node, f"a `{show(ty)}` is read-only and borrowed; it cannot be stored. Copy it with "
                                      f"`{copy}(...)`")
            return UNKNOWN
        if isinstance(ty, Fn):
            self.report("S417", node, "a function value cannot be stored; call it, or pass it on as an argument")
            return UNKNOWN
        if isinstance(ty, Exc):
            self.report("S422", node, "an exception object cannot be stored; read its fields")
            return UNKNOWN
        if isinstance(ty, Cap):
            self.report("S406", node, f"the capability `{ty.name}` can only be passed on: it cannot be stored, returned or copied")
            return UNKNOWN
        return ty

    def key(self, node: ast.expr, ty: Ty, what: str = "a dictionary key") -> Ty:
        if is_value(self.storable(node, ty)):
            return ty
        self.report("S407", node, f"{what} cannot have the mutable type `{show(ty)}`")
        return UNKNOWN

    def _name(self, expr: ast.Name) -> Ty:
        name = expr.id
        if name == "_":
            self.report("S401", expr, "`_` can only be assigned; give the value a name to use it")
            return UNKNOWN
        for scope in reversed(self.scopes):
            if name in scope:
                bound = scope[name]
                if bound is None:
                    self.report("S402", expr, f"`{name}` is bound by a later clause of this comprehension")
                    return UNKNOWN
                return self.state.narrowed.get((name,), bound)
        if name in self.local_names:
            return self._local(expr)
        module = self.module
        if name in module.constants:
            return module.constants[name]
        if name in module.unsupported:
            return UNKNOWN
        if name in module.functions or self.is_builtin(name):
            self.report("S417", expr, f"the function `{name}` can only be called, or passed to a `Callable` parameter")
        elif name in module.records or name in module.exceptions or name in module.enums or name in module.newtypes or name in _LITERAL_CLASSES:
            self.report("S417", expr, f"the class `{name}` is not a value")
        elif name in UNSUPPORTED_TYPES:
            self.reporter.later(expr, f"`{name}`")
        elif name in BUILTIN_NAMES or name in module.vocabulary:
            self.report("S414", expr, f"`{name}` is not an operation of the subset")
        else:
            self.report("S401", expr, f"`{name}` is not defined")
        return UNKNOWN

    def _local(self, expr: ast.Name) -> Ty:
        name = expr.id
        if self.in_old and name not in self.modes:
            self.report("S424", expr, f"`old(...)` is evaluated on entry, where the local variable `{name}` does not "
                                      f"exist")
            return UNKNOWN
        if name in self.unset:
            self.report("S424", expr, f"`{name}` has no value where an invariant holds: before the first round and after "
                                      f"the last; write `done(...)` for the elements so far")
            return UNKNOWN
        if name not in self.state.assigned:
            self.report("S402", expr, f"`{name}` may have no value here")
            return UNKNOWN
        if self.in_postcondition and not self.in_old and self.modes.get(name) == "own":
            self.report("S424", expr, f"`{name}` was handed over to the function, so it has no value on exit; write "
                                      f"`old({name})`")
        return self.state.narrowed.get((name,), self.declared.get(name, UNKNOWN))

    def enum_member(self, expr: ast.expr) -> Member | Unknown | None:
        """The member that `Color.RED` names. None: it is not an expression about an Enum class."""
        if not isinstance(expr, ast.Attribute) or not isinstance(expr.value, ast.Name) or self.is_variable(expr.value.id):
            return None
        info = self.module.enums.get(expr.value.id)
        if info is None:
            return None
        if expr.attr not in info.members:
            self.report("S401", expr, f"`{info.name}` has no member `{expr.attr}`; it has {', '.join(info.members)}")
        return info.members.get(expr.attr, UNKNOWN)

    def _attribute(self, expr: ast.Attribute) -> Ty:
        member = self.enum_member(expr)
        if member is not None:
            return self.module.enums[member.choice].ty if isinstance(member, Member) else UNKNOWN
        base = self.infer(expr.value)
        if isinstance(base, Unknown):
            return UNKNOWN
        if isinstance(base, Choice) and expr.attr in ("name", "value"):
            return STR if expr.attr == "name" else self.module.enums[base.name].value_type
        if (own := self.methods_of(base).get(expr.attr)) is not None and own.attribute:
            call = self.meant.setdefault(expr, ast.copy_location(ast.Call(expr, [], []), expr))
            assert isinstance(call, ast.Call)
            self.expr_types[call] = self.call_function(call, own, False, receiver=expr.value)
            return self.expr_types[call]
        if isinstance(base, Exc):
            fields = self.module.exceptions[base.name].fields or ()
            found = next((f.ty for f in fields if f.name == expr.attr), None)
            if found is None:
                self.report("S414", expr, f"`{base.name}` has no field `{expr.attr}`; messages and `args` are not "
                                          f"observable")
            return found or UNKNOWN
        if isinstance(base, Record):
            info = self.module.records[base.name]
            ty = info.field_type(expr.attr)
            if ty is not None:
                path = self.path(expr)
                return ty if path is None else self.state.narrowed.get(path, ty)
            if expr.attr in info.methods:
                self.report("S417", expr, f"the method `{expr.attr}` can only be called or passed to a `Callable` "
                                          f"parameter")
                return UNKNOWN
        elif expr.attr in (self.module.enums[base.name].methods if isinstance(base, Choice) else table.methods(base)):
            self.report("S417", expr, f"the method `{expr.attr}` can only be called or passed to a `Callable` parameter")
            return UNKNOWN
        if self.each_has(base, expr.attr, fields=True):
            return self.by_class(expr, expr.value, base, lambda x: ast.Attribute(x, expr.attr, ast.Load()))
        self._no_member(expr, base)
        return UNKNOWN

    def each_has(self, ty: Ty, name: str, *, fields: bool = False) -> bool:
        """Whether `ty` is a union of classes that all have a member `name`."""
        def has(part: Ty) -> bool:
            own = self.methods_of(part).get(name)
            return own is not None and not own.static and own.attribute == fields \
                or fields and isinstance(part, Record) and self.module.records[part.name].field_type(name) is not None

        return isinstance(ty, Union) and all(map(has, ty.members))

    def by_class(self, expr: ast.expr, receiver: ast.expr, ty: Ty, make: Callable[[ast.expr], ast.expr]) -> Ty:
        """`expr` for a receiver of several classes means `x.m() if isinstance(x, A) else x.m()`."""
        if self.path(receiver) is None:
            self.report("S410", expr, f"`{self.text(receiver)}` is `{show(ty)}`; assign it to a variable first")
            return UNKNOWN
        made = make(copy.deepcopy(receiver))
        for part in members(ty)[-2::-1]:
            made = ast.IfExp(is_a(receiver, part), make(copy.deepcopy(receiver)), made)
        placed(made, expr)
        self.meant[expr] = made
        return self.infer(made)

    def special(self, expr: ast.expr, name: str, receiver: ast.expr, *args: ast.expr) -> ast.expr | None:
        """The call of a special method that an operator means, if the class of the receiver has it."""
        ty = plain(self.expr_types.get(receiver, UNKNOWN))
        if self.each_has(ty, name) and self.path(receiver) is not None:
            self.by_class(expr, receiver, ty, lambda x: ast.Call(ast.Attribute(x, name, ast.Load()), copy.deepcopy([*args]), []))
            made = self.meant[expr]
            assert isinstance(made, ast.expr)
            return made
        fn = self.methods_of(ty).get(name)
        if fn is None:
            return None
        call = self.meant.get(expr)
        if not isinstance(call, ast.Call):
            call = ast.copy_location(ast.Call(ast.copy_location(ast.Attribute(receiver, name, ast.Load()), receiver), list(args), []), expr)
        self.expr_types[call] = self.call_function(call, fn, False, receiver=receiver)
        self.meant[expr] = call
        return call

    def _no_member(self, expr: ast.Attribute, base: Ty) -> None:
        if isinstance(base, Union):
            advice = "test `is not None` first" if NONE in base.members else "narrow it with `isinstance` or `match`"
            self.report("S410", expr, f"`{self.text(expr.value)}` is `{show(base)}`; {advice}")
        elif isinstance(base, Record) and any(f.name == expr.attr for f in self.module.records[base.name].fields):
            self.report("S414", expr, f"`{expr.attr}` is a field of `{show(base)}`, not a method")
        else:
            known = sorted({*self.module.records[base.name].methods} - {"__init__"}) + [f.name for f in self.module.records[base.name].fields] \
                if isinstance(base, Record) else [*sorted(self.module.enums[base.name].methods), "name", "value"] \
                if isinstance(base, Choice) else [n for n in table.methods(base) if not n.startswith("%")]
            listed = f"; it has {', '.join(known)}" if known else ""
            self.report("S414", expr, f"`{show(base)}` has no operation `{expr.attr}`{listed}")

    def _bounds(self, part: ast.Slice) -> None:
        for bound in (part.lower, part.upper):
            if bound is not None:
                self.check(bound, INT)

    def _change_slice(self, expr: ast.Call, row: ast.expr, part: ast.Slice, base: Ty, statement: bool) -> Ty:
        """`del xs[a:b]` and `xs[a:b] = ys`: for the later stages, methods of the list."""
        given, base = expr.args[1:], plain(base)
        if not isinstance(base, ListOf):
            if not isinstance(base, Unknown):
                self.report("S419", row, f"slices of `{show(base)}` cannot change; this is for lists")
            return NONE
        self.procedure_position(expr, "a new slice" if given else "del", statement, builtin=True)
        if not self.is_place(row) and not self.ghost:
            self.report("S415", row, "a slice can change only in a variable, a field or an element of one")
        self._bounds(part)
        name = "%paste" if given else "%cut"
        if given:
            self.require_copyable(expr, base)
            method = table.methods(base)[name]
            self._method_arguments(ast.copy_location(ast.Call(row, given, []), expr), replace(method, params=method.params[:1]))
        bounds = [b if b is not None else ast.Constant(None) for b in (part.lower, part.upper)]
        self.expr_types |= {b: NONE for b in bounds if is_none(b)}
        made = ast.Call(ast.Attribute(row, name, ast.Load()), [*given, *bounds], [])
        placed(made, expr)
        self.meant[expr] = made
        self.expr_types[made] = NONE
        return NONE

    def _some_items(self, expr: ast.Subscript, part: ast.Slice) -> ast.Tuple | None:
        """A slice of a tuple of fixed length as a tuple of its items, if the bounds are literals."""
        low, high = (None if b is None else int_literal(b) for b in (part.lower, part.upper))
        if part.lower is not None and low is None or part.upper is not None and high is None:
            return None
        items = self._items(expr.value) or []
        made = ast.Tuple(items[::-1] if part.step is not None else items[low:high], ast.Load())
        placed(made, expr)
        self.meant[expr] = made
        return made

    def _subscript(self, expr: ast.Subscript) -> Ty:
        base = plain(self.infer(expr.value))
        if isinstance(expr.slice, ast.Slice):
            self._bounds(expr.slice)
            if isinstance(base, TupleFix) and (made := self._some_items(expr, expr.slice)) is not None:
                if made.elts:
                    return self.infer(made)
                self.report("S414", expr, f"this slice of a `{show(base)}` is always empty")
                return UNKNOWN
            if isinstance(base, (DictOf, MapView, TupleFix)) or not (isinstance(base, SeqView) or base == STR
                                                                     or isinstance(base, (ListOf, TupleOf, Unknown))):
                advice = "; annotate the variable as `tuple[T, ...]` to have a sequence" if isinstance(base, TupleFix) else \
                    f"; take the slice of `list({self.text(expr.value)})`" if isinstance(base, DequeOf) else ""
                self.report("S419", expr, f"`{show(base)}` cannot be sliced{advice}")
                return UNKNOWN
            self.require_copyable(expr, base)
            return base
        if (call := self.special(expr, "__getitem__", expr.value, expr.slice)) is not None:
            return self.expr_types[call]
        match base:
            case ListOf(elem) | DequeOf(elem) | TupleOf(elem) | SeqView(elem):
                self.check(expr.slice, INT)
                return elem
            case DictOf(key, value) | MapView(key, value):
                self.check(expr.slice, key)
                if isinstance(base, DictOf) and base.filling:
                    self.reads_default(expr)
                return value
            case TupleFix(items):
                index = int_literal(expr.slice)
                if index is None and element(base) is not None:
                    self.check(expr.slice, INT)
                    return items[0]
                if index is None or not -len(items) <= index < len(items):
                    self.report("S410", expr.slice, f"the index into `{show(base)}` must be an integer literal in range")
                    return UNKNOWN
                return items[index]
            case Unknown():
                self.infer(expr.slice)
                return UNKNOWN
            case _:
                self.infer(expr.slice)
                if base == STR:
                    self.check(expr.slice, INT)
                    return STR
                advice = "; test `is not None` first" if NONE in members(base) else ""
                self.report("S419", expr, f"`{show(base)}` cannot be indexed{advice}")
                return UNKNOWN

    def reads_default(self, expr: ast.Subscript) -> None:
        """`d[k]` of a `defaultdict` adds a missing key. Specifications only read, so there the key has to be known."""
        if self.ghost or expr in self.filled or self._has_key(expr):
            return
        adds = f"`{self.text(expr)}` adds the key if it is missing"
        if self.is_lent(expr.value):
            self.report("S505", expr, f"{adds}, but the dictionary belongs to the caller; use `.get(...)` with a default")
        else:
            self.report("S416", expr, f"{adds}, but Python evaluates something else of this statement before it; "
                                      f"use `.get(...)` with a default, or a statement of its own")

    def is_lent(self, expr: ast.expr) -> bool:
        """Whether a place is in a parameter that the function can only read."""
        path = self.path(expr)
        return path is not None and path[0] in self.lent and not any(path[0] in s for s in self.scopes)

    def _has_key(self, expr: ast.Subscript) -> bool:
        """Whether a loop over the dictionary itself gives the key."""
        key, place = expr.slice, self.path(expr.value)
        return isinstance(key, ast.Name) and any(
            name == key.id and found == place and not any(name in s or found[0] in s for s in self.scopes[depth:])
            for name, found, depth in self.known_keys)

    @contextmanager
    def keys_known(self, target: ast.expr, source: ast.expr, body: Sequence[ast.stmt] = ()) -> Generator[None]:
        """`for k in d` and `for k in d.keys()`, where nothing can add or remove a key. `body`: what could give the names other values."""
        match source:
            case ast.Call(ast.Attribute(dictionary, "keys"), []):
                source = dictionary
            case ast.Call(ast.Name("sorted" | "list"), [dictionary]) if not body:
                source = dictionary
            case _:
                pass
        path = self.path(source)
        stored = {n.id if isinstance(n, ast.Name) else n.attr for s in body for n in ast.walk(s)
                  if isinstance(n, (ast.Name, ast.Attribute)) and isinstance(n.ctx, ast.Store)}
        before = len(self.known_keys)
        if isinstance(target, ast.Name) and path is not None and not stored & {target.id, *path}:
            self.known_keys.append((target.id, path, len(self.scopes)))
        try:
            yield
        finally:
            del self.known_keys[before:]

    def _shares(self, node: ast.AST, message: str) -> None:
        """Two references to something mutable. Specifications change nothing, so there it makes no difference."""
        if not self.ghost:
            self.report("S425", node, message)

    def require_copyable(self, node: ast.AST, ty: Ty) -> None:
        if not table.copy_is_safe(ty):
            self._shares(node, f"this copies references to the mutable elements of `{show(ty)}`, so two "
                               f"containers would share them; use `clone(...)`, or build new elements")

    def _spread(self, expr: ast.List | ast.Tuple | ast.Set | ast.Dict) -> ast.expr | None:
        """What a display with `*xs` or `**d` in it means: `[1, *xs]` is `[1] + list(xs)`. None for other displays."""
        if not any(k is None for k in expr.keys) if isinstance(expr, ast.Dict) else not any(isinstance(e, ast.Starred) for e in expr.elts):
            return None
        parts: list[ast.expr] = []
        display: ast.expr | None = None                             # the last part, while it can take more items
        empty = ast.Dict([], []) if isinstance(expr, ast.Dict) else ast.List([], ast.Load()) if isinstance(expr, ast.List) else \
            ast.Set([]) if isinstance(expr, ast.Set) else ast.Tuple([], ast.Load())

        def add(item: ast.expr, key: ast.expr | None = None) -> None:
            nonlocal display
            if display is None:
                parts.append(display := copy.deepcopy(empty))
            if isinstance(display, ast.Dict):
                display.keys.append(key)
                display.values.append(item)
            elif isinstance(display, (ast.List, ast.Tuple, ast.Set)):
                display.elts.append(item)

        def spread(value: ast.expr, kind: type[Ty], name: str) -> None:
            nonlocal display
            display, ty = None, self.infer(value) if isinstance(value, ast.IfExp) else None
            is_one = isinstance(ty, kind) and not (isinstance(ty, DictOf) and ty.filling or isinstance(ty, SetOf) and ty.frozen)
            parts.append(value if is_one and not isinstance(expr, ast.Set) else ast.Call(ast.Name(name, ast.Load()), [value], []))

        if isinstance(expr, ast.Dict):
            for key, value in zip(expr.keys, expr.values, strict=True):
                if key is None:
                    spread(value, DictOf, "dict")
                else:
                    add(value, key)
        else:
            kind, name = (ListOf, "list") if isinstance(expr, ast.List) else (SetOf, "set") if isinstance(expr, ast.Set) else (TupleOf, "tuple")
            for item in expr.elts:
                if not isinstance(item, ast.Starred):
                    add(item)
                elif isinstance(expr, ast.Tuple) and (items := self._items(item.value)) is not None:
                    for each in items:
                        add(each)
                else:
                    spread(item.value, kind, name)
        if not parts or len(parts) == 1 and isinstance(parts[0], ast.IfExp) and not isinstance(expr, ast.Set):
            parts.append(empty)                                     # the result is a new object
        made = parts[0]
        for part in parts[1:]:
            made = ast.BinOp(made, ast.BitOr() if isinstance(expr, (ast.Set, ast.Dict)) else ast.Add(), part)
        placed(made, expr)
        self.meant[expr] = made
        return made

    def _items(self, expr: ast.expr) -> list[ast.expr] | None:
        """The items of a tuple of fixed length, each as an expression. The tuple has to have a name."""
        if isinstance(expr, ast.Tuple) and not any(isinstance(e, ast.Starred) for e in expr.elts):
            return expr.elts
        ty = plain(self.infer(expr))
        if not isinstance(ty, TupleFix):
            return None
        if isinstance(made := self.meant.get(expr), ast.Tuple):
            return made.elts
        if not self.is_place(expr) or any(isinstance(n, ast.Call) or n in self.meant for n in ast.walk(expr)):
            self.report("S414", expr, f"give this `{show(ty)}` a name first; its items are read one by one")
        return [ast.Subscript(expr, ast.Constant(n), ast.Load()) for n in range(len(ty.items))]

    def _dict(self, expr: ast.Dict) -> Ty:
        if not expr.keys:
            return self._empty(expr)
        keys = [self.key(k, self.infer(k)) for k in expr.keys if k is not None]
        values = [self.storable(v, self.infer(v)) for v in expr.values]
        return DictOf(self.common(expr, keys), self.common(expr, values))

    def _fstring(self, expr: ast.JoinedStr) -> Ty:
        for part in expr.values:
            if isinstance(part, ast.FormattedValue):
                ty = plain(self.infer(part.value))
                if formats.literal(part) == "" and (call := self.special(part, "__str__", part.value)) is not None:
                    self.meant[part] = ast.copy_location(ast.FormattedValue(call, -1, part.format_spec), part)
                    continue
                if not same(ty, STR) and not same(ty, INT):
                    advice = "use `str(...)`" if ty == BOOL else "build the text from its parts"
                    self.report("S410", part.value, f"an f-string field must be `str` or `int`, not `{show(ty)}`; "
                                                    f"{advice}")
                elif (spec := formats.literal(part)) is not None and formats.width(spec, ty == INT) is None:
                    self.report("S122", part, f"invalid format spec for `{show(ty)}`; {formats.FIELDS}")
        return STR

    # --- operators ----------------------------------------------------------------------------------

    def _sign(self, expr: ast.UnaryOp) -> Ty:
        ty = plain(self.infer(expr.operand))
        if isinstance(expr.op, ast.USub) and (call := self.special(expr, "__neg__", expr.operand)) is not None:
            return self.expr_types[call]
        if not same(ty, INT):
            symbol = "-" if isinstance(expr.op, ast.USub) else "+" if isinstance(expr.op, ast.UAdd) else "~"
            self.report("S419", expr, f"unary `{symbol}` is not defined on `{show(ty)}`",
                        self._as_int(expr.operand) if ty == BOOL else None)
            return UNKNOWN
        return INT

    def _as_int(self, expr: ast.expr) -> Fix:
        return self.wrap(expr, "int(", ")", "convert the bool with int()")

    def _binary(self, expr: ast.BinOp) -> Ty:
        left, right = expr.left, expr.right
        if isinstance(expr.op, ast.Add):
            # `xs + [x]`: the display takes its type from the other operand.
            if _is_display(right) and not _is_display(left):
                ty = self.infer(left)
                if isinstance(ty, (ListOf, TupleOf)):
                    self.check(right, ty)
                    self.require_copyable(expr, ty)
                    return ty
                return self.operator(expr, expr.op, ty, self.infer(right), left, right)
            if _is_display(left) and not _is_display(right):
                ty = self.infer(right)
                if isinstance(ty, (ListOf, TupleOf)):
                    self.check(left, ty)
                    self.require_copyable(expr, ty)
                    return ty
                return self.operator(expr, expr.op, self.infer(left), ty, left, right)
        if isinstance(expr.op, _SET_OPERATORS):
            self._keys_as_sets(left, right)
        if isinstance(expr.op, _SET_OPERATORS) and _is_display(left) != _is_display(right):
            # `s | {x}`: likewise.
            known, display = (right, left) if _is_display(left) else (left, right)
            ty = self.infer(known)
            if isinstance(ty, SetOf) and not ty.frozen or isinstance(ty, DictOf) and isinstance(expr.op, ast.BitOr):
                self.check(display, ty)
                self.require_copyable(expr, ty)
                return ty
            types = (self.infer(display), ty) if display is left else (ty, self.infer(display))
            return self.operator(expr, expr.op, *types, left, right)
        if isinstance(expr.op, ast.Mult):
            return self.operator(expr, expr.op, self._repeatable(left), self._repeatable(right), left, right)
        return self.operator(expr, expr.op, self.infer(left), self.infer(right), left, right)

    def _repeatable(self, expr: ast.expr) -> Ty:
        """The type of an operand of `*`. The length of `(x,) * n` is not known, so the display is a `tuple[T, ...]`."""
        ty = self.infer(expr)
        if isinstance(expr, ast.Tuple) and isinstance(ty, TupleFix) and ty.items and all(same(t, ty.items[0]) for t in ty.items):
            ty = TupleOf(ty.items[0])
            self.check(expr, ty)
        return ty

    def operator(self, node: ast.AST, op: ast.operator, left: Ty, right: Ty, left_expr: ast.expr,
                 right_expr: ast.expr) -> Ty:
        """The result of `left op right`."""
        left, right = plain(left), plain(right)
        if isinstance(node, ast.BinOp) and (call := self.special(node, SPECIAL_OPERATORS.get(type(op), ""), left_expr, right_expr)) is not None:
            return self.expr_types[call]
        if isinstance(left, Unknown) or isinstance(right, Unknown):
            return UNKNOWN
        if left == right == INT and isinstance(op, (*_ARITHMETIC, *_BITWISE)):
            return INT
        if isinstance(op, ast.Add):
            if left == right == STR:
                return STR
            for ty in (left, right):
                if isinstance(ty, (ListOf, TupleOf)) and is_subtype(left, ty) and is_subtype(right, ty):
                    self.require_copyable(node, ty)
                    return ty
        if isinstance(op, ast.Mult):
            for ty, count in ((left, right), (right, left)):
                if count == INT and (ty == STR or isinstance(ty, (ListOf, TupleOf))):
                    self.require_copyable(node, ty)
                    return ty
        if isinstance(op, ast.BitOr) and isinstance(left, DictOf) and same(left, right):
            self.require_copyable(node, left)
            return left
        if isinstance(op, _SET_OPERATORS) and isinstance(left, SetOf) and same(left, right):
            return left
        fix = None
        for ty, expr in ((left, left_expr), (right, right_expr)):
            if ty == BOOL and isinstance(op, (*_ARITHMETIC, *_BITWISE)):
                fix = self._as_int(expr)
        advice = "; `bool` is not a number, convert it with `int(...)`" if fix is not None else ""
        optional = next((e for t, e in ((left, left_expr), (right, right_expr)) if NONE in members(t)), None)
        if optional is not None:
            advice = f"; test `{self.text(optional)} is not None` first"
        self.report("S419", node, f"`{_symbol(op)}` is not defined on `{show(left)}` and `{show(right)}`{advice}", fix)
        return UNKNOWN

    # --- conditions and narrowing -------------------------------------------------------------------

    def condition(self, expr: ast.expr, is_test: bool = True) -> tuple[State | None, State | None]:
        """Check a condition. Returns the states in which it is true and false; None if it never is.

        `is_test` says that only the truth of the expression matters, so a truthiness test can be
        rewritten in place.
        """
        match expr:
            case ast.UnaryOp(op=ast.Not()):
                holds, fails = self.condition(expr.operand)
                self.expr_types[expr] = BOOL
                return fails, holds
            case ast.BoolOp():
                self.expr_types[expr] = BOOL
                return self._connective(expr, is_test)
            case ast.Compare():
                self.expr_types[expr] = BOOL
                return self._compare(expr)
            case ast.Call(func=ast.Name(id="isinstance")) if self.is_builtin("isinstance"):
                self.expr_types[expr] = BOOL
                return self._isinstance(expr)
            case ast.Constant(value=bool() as value):
                self.expr_types[expr] = BOOL
                return (self.state, None) if value else (None, self.state)
            case _:
                self.tests.pop(expr, None)
                ty = self.infer(expr)
                if same(ty, BOOL):
                    return self.state, self.state
                mixed = NONE in members(ty) and plain(without(ty, (NONE,))) in (INT, BOOL)
                made = self._truth(expr, ty) if is_test and not self.ghost and not mixed else None
                if made is None:
                    self._not_bool(expr, ty, is_test)
                    return self.state, self.state
                placed(made, expr)
                self.tests[expr], self.settled[expr] = made, ty
                return self.condition(made)

    def _truth(self, expr: ast.expr, ty: Ty, value: ast.expr | None = None) -> ast.expr | None:
        """The test that Python makes when it takes a value of type `ty` for a condition.

        None if the class decides, if the answer is always the same, or if it mixes up None with 0 or False. `value`: what
        stands for the value in a second look at it. Without it, `expr` gets a name if there is one.
        """
        rest = plain(without(ty, (NONE,)))
        if rest == NEVER:
            return None
        objects = all(map(self._always_true, members(rest)))
        sized = rest == STR or isinstance(rest, (ListOf, DequeOf, DictOf, SetOf, TupleOf, SeqView, MapView))
        if not objects and not sized and rest not in (INT, BOOL):
            return None

        def test(e: ast.expr) -> ast.expr:
            if rest == BOOL:
                return e
            return ast.Compare(ast.Call(ast.Name("len", ast.Load()), [e], []), [ast.Gt()], [ast.Constant(0)]) if sized \
                else ast.Compare(e, [ast.NotEq()], [ast.Constant(0)])

        if NONE not in members(ty):
            return None if objects else test(expr)
        if objects:
            return ast.Compare(expr, [ast.IsNot()], [ast.Constant(None)])
        first, again = (expr, value) if value is not None else self._once(expr)
        return ast.BoolOp(ast.And(), [ast.Compare(first, [ast.IsNot()], [ast.Constant(None)]), test(again)])

    def _once(self, expr: ast.expr) -> tuple[ast.expr, ast.expr]:
        """`expr`, and what stands for its value afterwards."""
        if self.path(expr) is not None:
            return expr, copy.deepcopy(expr)
        self.kept += 1
        name = f"%v{self.kept}"
        return ast.NamedExpr(ast.Name(name, ast.Store()), expr), ast.Name(name, ast.Load())

    def _always_true(self, ty: Ty) -> bool:
        return isinstance(ty, TupleFix) and len(ty.items) > 0 or isinstance(ty, (Record, Choice)) and "__len__" not in self.methods_of(ty)

    def _operands(self, expr: ast.BoolOp) -> ast.expr | None:
        """The conditional expression that `a or b` stands for, which gives one of the operands. None: it is a condition."""
        self.meant.pop(expr, None)
        if self.ghost or all(map(_is_condition, expr.values)):
            return None
        first, others = expr.values[0], expr.values[1:]
        rest: ast.expr = others[0] if len(others) == 1 else ast.copy_location(ast.BoolOp(expr.op, others), others[0])
        either = isinstance(expr.op, ast.Or)
        ty = BOOL if _is_condition(first) else self.infer(first)
        if not _is_condition(first):
            self.settled[first] = ty
        made: ast.expr | None = first
        value: ast.expr = ast.Constant(either)
        if ty != BOOL:
            zero = either and isinstance(rest, ast.Constant) and rest.value is not None and not rest.value
            if NONE in members(ty) and plain(without(ty, (NONE,))) in (INT, BOOL) and not zero:
                return None
            named, value = self._once(first)
            made = self._truth(named, ty, copy.deepcopy(value))
        if made is None:
            return None
        made = ast.IfExp(made, value, rest) if either else ast.IfExp(made, rest, value)
        placed(made, expr)
        self.meant[expr] = made
        return made

    def _connective(self, expr: ast.BoolOp, is_test: bool) -> tuple[State | None, State | None]:
        conjunction = isinstance(expr.op, ast.And)
        exits: list[State | None] = []
        with self.under(self.state):
            current: State | None = self.state
            for value in expr.values:
                self.state = current or self.state
                if not is_test and any(not same(self.expr_types.get(v, BOOL), BOOL) for v in expr.values[:expr.values.index(value)]):
                    self.infer(value)                              # one message is enough
                    continue
                holds, fails = self.condition(value, is_test)
                stay, leave = (holds, fails) if conjunction else (fails, holds)
                if current is not None:
                    exits.append(leave)
                    current = stay
        left = join(exits)
        return (current, left) if conjunction else (left, current)

    def _not_bool(self, expr: ast.expr, ty: Ty, is_test: bool) -> None:
        fix: Fix | None = None
        rest = plain(without(ty, (NONE,)))
        sized = any("__len__" in self.methods_of(m) for m in members(rest))
        if isinstance(ty, Unknown):
            advice = "write the comparison"
        elif ty == NONE:
            advice = "it is always None"
        elif rest in (INT, BOOL) and NONE in members(ty):
            advice = f"None and {'0' if rest == INT else 'False'} would be the same; write `is not None`, or compare the value"
        elif sized:
            advice = "its class has `__len__`, which decides; write `len(...) > 0`" + (" or `is not None`" if NONE in members(ty) else "")
        elif NONE in members(ty):
            advice = "write `is not None`"
            if is_test and all(isinstance(m, Record) for m in members(rest)):
                fix = self.wrap(expr, "", " is not None", "test for None", atom=True)
            elif rest in (INT, STR) or isinstance(rest, (ListOf, DequeOf, DictOf, SetOf, TupleOf)):
                advice += f", and test the `{show(rest)}` separately if an empty or zero value matters"
        elif all(map(self._always_true, members(ty))):
            advice = "it is always true"
        elif ty == STR or isinstance(ty, (ListOf, DequeOf, DictOf, SetOf, TupleOf, SeqView, MapView)):
            advice = "write `len(...) > 0`"
            if is_test:
                fix = self.wrap(expr, "len(", ") > 0", "test the length")
        elif ty == INT:
            advice = "write `!= 0`"
            if is_test:
                fix = self.wrap(expr, "", " != 0", "compare with zero", atom=True)
        else:
            advice = "write the comparison"
        self.report("C413", expr, f"a condition must be `bool`, not `{show(ty)}`; {advice}", fix)

    def _compare(self, expr: ast.Compare) -> tuple[State | None, State | None]:
        operands = [expr.left, *expr.comparators]
        if len(expr.ops) == 1 and isinstance(expr.ops[0], (ast.Is, ast.IsNot)) and not is_none(expr.left) and not is_none(operands[1]):
            if not any(isinstance(self.enum_member(e), Member) for e in operands):
                self.report("S111", expr, "`is` compares object identity")
            self._equality(expr, *operands)
            return self.state, self.state
        if len(expr.ops) == 1 and isinstance(expr.ops[0], (ast.Is, ast.IsNot)):
            subject = operands[1] if is_none(operands[0]) else operands[0]
            ty = self.infer(subject)
            absent, present = self._narrow(subject, ty, [m for m in members(ty) if m == NONE])
            return (absent, present) if isinstance(expr.ops[0], ast.Is) else (present, absent)
        types: dict[ast.expr, Ty] = {}
        if not any(isinstance(op, (ast.In, ast.NotIn)) for op in expr.ops):
            self._keys_as_sets(*operands)
        for op, left, right in zip(expr.ops, operands, operands[1:]):
            match op:
                case ast.Is() | ast.IsNot():
                    self.infer(right)
                case ast.Eq() | ast.NotEq():
                    self._equality(expr, left, right)
                case ast.In() | ast.NotIn():
                    self._membership(expr, left, right)
                case _:
                    self._ordering(expr, types, left, right)
        return self.state, self.state

    def _equality(self, node: ast.expr, left: ast.expr, right: ast.expr, *, parts: bool = False) -> None:
        """`parts`: objects are compared by what is in them, also if their class has no `__eq__`."""
        # A display takes its type from the other side: `xs == []`.
        for one, other in ((left, right), (right, left)):
            if _is_display(other) and not _is_display(one):
                ty = self.infer(one)
                if any(isinstance(m, (ListOf, DictOf, SetOf, TupleOf, TupleFix)) for m in members(ty)):
                    self.check(other, unfilled(ty))
                    if not parts:
                        self._identity(node, ty)
                    return
                self._comparable(node, ty, self.infer(other), parts)
                return
        self._comparable(node, self.infer(left), self.infer(right), parts)

    def _without_equality(self, ty: Ty, known: frozenset[str] = frozenset()) -> str | None:
        """The class in a type that has no `__eq__`: Python would compare which object it is, and not what is in it."""
        match ty:
            case Record(name=name) if name not in known:
                info = self.module.records[name]
                parts: Iterable[Ty] = [f.ty for f in info.fields]
                return name if info.plain else next(filter(None, (self._without_equality(p, known | {name}) for p in parts)), None)
            case ListOf(elem) | DequeOf(elem) | TupleOf(elem) | SetOf(elem) | SeqView(elem) | DictOf(_, elem) | MapView(_, elem):
                return self._without_equality(elem, known)
            case TupleFix(parts) | Union(parts):
                return next(filter(None, (self._without_equality(p, known) for p in parts)), None)
            case _:
                return None

    def _identity(self, node: ast.expr, ty: Ty) -> bool:
        name = self._without_equality(ty)
        if name is not None:
            self.report("S411", node, f"`{name}` has an `__init__` and no equality: `==` would only say whether it is the same object; "
                                      f"compare the fields, or use `@dataclass`")
        return name is not None

    def _comparable(self, node: ast.expr, left: Ty, right: Ty, parts: bool = False) -> None:
        left, right = unfilled(left), unfilled(right)
        if not parts and NONE not in (left, right) and (self._identity(node, left) or self._identity(node, right)):
            return
        if not has_equality(left) or not has_equality(right):
            advice = "; compare copies, such as `tuple(a) == tuple(b)`" \
                if isinstance(left, SeqView) or isinstance(right, SeqView) else ""
            bad = left if not has_equality(left) else right
            self.report("S411", node, f"`==` is not defined on `{show(bad)}`{advice}")
        elif not is_subtype(left, right) and not is_subtype(right, left):
            self.report("S411", node, f"`{show(left)}` and `{show(right)}` are different types and never comparable")

    def _membership(self, node: ast.expr, item: ast.expr, container: ast.expr) -> None:
        left = self.infer(item)
        hashed = text = False
        if isinstance(container, (ast.Tuple, ast.List)) and container.elts and self._spread(container) is None:
            elem = union(self.infer(e) for e in container.elts)
        elif isinstance(container, ast.Call) and self._is_iterator_call(container):
            elem = self.iterable(container)
            hashed = isinstance(container.func, ast.Attribute) and container.func.attr == "keys"
        else:
            ty = plain(self.infer(container))
            if isinstance(node, ast.Compare) and "__contains__" in self.methods_of(ty):
                self._own_membership(node, item, container)
                return
            hashed = isinstance(ty, (DictOf, MapView, SetOf))
            text = ty == STR
            found = element(ty)
            if found is None and isinstance(ty, TupleFix):
                found = union(ty.items)
            if found is None:
                self.report("S419", node, f"`in` is not defined on `{show(ty)}`")
                return
            elem = found
        if elem == STR and text and not isinstance(left, Unknown) and plain(left) != STR:
            advice = "; test `is not None` first" if NONE in members(left) else ""
            self.report("S411", node, f"`in` on a `str` looks for a `str`, not `{show(left)}`{advice}")
        elif (name := self._without_equality(left)) is not None:
            self.report("S411", node, f"`{name}` has an `__init__` and no equality, so `in` would look for the same object")
        elif not has_equality(left) or (not is_subtype(left, elem) and not is_subtype(elem, left)):
            self.report("S411", node, f"`{show(left)}` can never be an element of a container of `{show(elem)}`")
        elif (pair := next(((a, b) for a in members(left) for b in members(elem) if confusable(a, b)), None)) is not None:
            self.report("S411", node, f"`in` would also compare `{show(pair[0])}` with `{show(pair[1])}`; test for elements of one type")
        elif hashed and not is_value(left):
            self.report("S411", node, f"a `{show(left)}` may be mutable, and looking up a mutable value as a key fails")

    def _own_membership(self, node: ast.Compare, item: ast.expr, container: ast.expr) -> None:
        """`x in c` evaluates `x` first, and a call evaluates `c` first."""
        if len(node.ops) > 1 or self.path(container) is None:
            self.report("S419", node, f"give `{self.text(container)}` a name, and use a comparison of its own for `in`")
            return
        call = self.special(node, "__contains__", container, item)
        if call is not None and isinstance(node.ops[0], ast.NotIn):
            self.expr_types[call] = BOOL
            self.meant[node] = ast.copy_location(ast.UnaryOp(ast.Not(), call), node)

    def _ordering(self, node: ast.expr, types: dict[ast.expr, Ty], left: ast.expr, right: ast.expr) -> None:
        for operand in (left, right):
            if operand not in types:
                types[operand] = plain(self.infer(operand))
        a, b = types[left], types[right]
        if isinstance(node, ast.Compare) and len(node.ops) == 1 and self.special(node, SPECIAL_OPERATORS[type(node.ops[0])], left, right):
            return
        if isinstance(a, SetOf) and same(a, b):                             # subset
            return
        if not (same(a, b) and is_ordered(a) or begins(a, b) or begins(b, a)):
            advice = "; test `is not None` first" if NONE in (*members(a), *members(b)) else ""
            self.report("S412", node, f"`<` and `>` are not defined on `{show(a)}` and `{show(b)}`; both sides must be "
                                      f"`int`, `str` or the same fixed tuple of them{advice}")

    def _narrow(self, subject: ast.expr, ty: Ty, chosen: Sequence[Ty]) -> tuple[State | None, State | None]:
        """The states in which `subject` is, and is not, one of `chosen`."""
        path = self.path(subject)
        if path is None or isinstance(ty, Unknown):
            return self.state, self.state
        kept, dropped = union(chosen), without(ty, chosen)
        return (None if kept == NEVER else self.state.narrow(path, kept),
                None if dropped == NEVER else self.state.narrow(path, dropped))

    def class_name(self, expr: ast.expr) -> str | None:
        """The run-time class named in `isinstance` or a class pattern."""
        if isinstance(expr, ast.Name) and not self.is_variable(expr.id):
            if expr.id in self.module.records or expr.id in self.module.enums or expr.id in _LITERAL_CLASSES:
                return expr.id
        return None

    def _isinstance(self, expr: ast.Call) -> tuple[State | None, State | None]:
        if len(expr.args) != 2 or expr.keywords:
            self.report("S415", expr, "`isinstance` takes a value and a class")
            return self.state, self.state
        subject, classes = expr.args
        ty = self.infer(subject)
        chosen: list[Ty] = []
        for cls in classes.elts if isinstance(classes, ast.Tuple) else [classes]:
            name = self.class_name(cls)
            found = [m for m in members(ty) if name is not None and runtime_class(m) == name]
            if isinstance(ty, Unknown) or (isinstance(cls, ast.Name) and cls.id in self.module.unsupported):
                continue
            if not found and not (isinstance(classes, ast.Tuple) and name is not None and is_family(classes.elts, cls)):
                self.report("S410", cls, f"`{self.text(cls)}` is not a member of `{show(ty)}`, the type of "
                                         f"`{self.text(subject)}`")
            chosen += found
        return self._narrow(subject, ty, chosen)

    # --- checking against an expected type ------------------------------------------------------------

    def check(self, expr: ast.expr, want: Ty) -> None:
        """`expr` must have type `want`. Displays and conditionals take their type from `want`."""
        if isinstance(expr, ast.Name) and self.starts.is_open(expr):
            self.starts.wants(expr.id, want)
        if self._check_shape(expr, want):
            self.expr_types[expr] = want
        else:
            made = self.expected_object(expr, want) if isinstance(expr, ast.Call) else None
            self.require(expr, self.infer(expr) if made is None else made, want)

    def _check_shape(self, expr: ast.expr, want: Ty) -> bool:
        match expr:
            case ast.BoolOp() if (made := self._operands(expr)) is not None:
                self.check(made, want)
                return True
            case ast.IfExp():
                holds, fails = self.condition(expr.test)
                with self.under(holds):
                    self.check(expr.body, want)
                with self.under(fails):
                    self.check(expr.orelse, want)
                return True
            case ast.List() | ast.Tuple() | ast.Set() | ast.Dict() if (made := self._spread(expr)) is not None:
                self.check(made, want)
                return True
            case ast.List(elts=elts):
                for m in members(want):
                    if isinstance(m, ListOf):
                        for elt in elts:
                            self.check(elt, m.elem)
                        return True
                    if isinstance(m, DequeOf) and not elts:
                        self.report("S410", expr, f"an empty `{show(m)}` is `deque()`")
                        return True
            case ast.Tuple(elts=elts):
                for m in members(want):
                    if isinstance(m, TupleOf):
                        for elt in elts:
                            self.check(elt, m.elem)
                        return True
                    if isinstance(m, TupleFix) and len(m.items) == len(elts):
                        for elt, item in zip(elts, m.items, strict=True):
                            self.check(elt, item)
                        return True
            case ast.Dict():
                for m in members(want):
                    if isinstance(m, DictOf) and not m.filling:
                        for key, value in zip(expr.keys, expr.values, strict=True):
                            if key is not None:
                                self.check(key, m.key)
                            self.check(value, m.value)
                        return True
                    if isinstance(m, DictOf) and not expr.keys:
                        self.report("S410", expr, f"a `{show(m)}` starts as `defaultdict({factory(m.value)})`")
                        return True
            case ast.Call(ast.Name(name)) if self.is_builtin(name) and self.module.vocabulary.get(name) == "defaultdict":
                for m in members(want):
                    if isinstance(m, DictOf) and m.filling:
                        self._empty_default(expr, m)
                        return True
            case ast.Set(elts=elts):
                for m in members(want):
                    if isinstance(m, SetOf) and not m.frozen:
                        for elt in elts:
                            self.check(elt, m.elem)
                        return True
            case ast.SetComp():
                for m in members(want):
                    if isinstance(m, SetOf) and not m.frozen:
                        with self.comprehension(expr.generators, ordered=False):
                            self.check(expr.elt, m.elem)
                        return True
            case ast.ListComp():
                for m in members(want):
                    if isinstance(m, ListOf):
                        with self.comprehension(expr.generators):
                            self.check(expr.elt, m.elem)
                        return True
            case ast.DictComp(value=ast.expr() as value):
                for m in members(want):
                    if isinstance(m, DictOf) and not m.filling:
                        with self.comprehension(expr.generators):
                            self.check(expr.key, m.key)
                            self.check(value, m.value)
                        return True
            case ast.BinOp(op=ast.Add() | ast.Mult()):
                return self._check_concatenation(expr, want)
            case ast.Call(func=ast.Name(id=name)) if self.is_builtin(name) and (kind := self.module.vocabulary.get(name, name)) in _CONTAINERS:
                return self._check_conversion(expr, kind, want)
            case _:
                pass
        return False

    def _check_concatenation(self, expr: ast.BinOp, want: Ty) -> bool:
        """`[None] * n` and `[] + xs`, where a display cannot be inferred alone."""
        target = next((m for m in members(want) if isinstance(m, (ListOf, TupleOf))), None)
        displays = [e for e in (expr.left, expr.right) if _is_display(e)]
        if target is None or not displays or isinstance(expr.op, ast.Mult) and len(displays) > 1:
            return False
        for operand in (expr.left, expr.right):
            if isinstance(expr.op, ast.Mult) and operand not in displays:
                self.check(operand, INT)
            else:
                self.check(operand, target)
        self.require_copyable(expr, target)
        return True

    def _check_conversion(self, expr: ast.Call, name: str, want: Ty) -> bool:
        target = next((m for m in members(want) if isinstance(m, _CONTAINERS[name]) and runtime_class(m) == name and unfilled(m) == m), None)
        if target is None or expr.keywords or len(expr.args) > 1:
            return False
        if expr.args:
            if isinstance(target, DictOf):
                if not isinstance(expr.args[0], ast.GeneratorExp):
                    return False
                self.elements(expr.args[0], TupleFix((target.key, target.value)))
            else:
                assert isinstance(target, (ListOf, DequeOf, TupleOf, SetOf))
                self.elements(expr.args[0], target.elem, ordered=not isinstance(target, SetOf))
                if not isinstance(expr.args[0], ast.GeneratorExp):
                    self.require_copyable(expr, target)
        return True

    def require(self, expr: ast.expr, got: Ty, want: Ty) -> None:
        if is_subtype(got, want):
            return
        advice, fix = "", None
        if got == BOOL and INT in members(want):
            advice, fix = "; convert it with `int(...)`", self._as_int(expr)
        elif NONE in members(got) and is_subtype(without(got, (NONE,)), want):
            advice = "; it may be None here, test `is not None` first"
        elif isinstance(got, SetOf) and isinstance(want, SetOf) and same(got.elem, want.elem):
            advice = f"; convert it with `{want.name}(...)`"
        elif isinstance(got, SetOf) and isinstance(want, ListOf) and same(got.elem, want.elem):
            advice = "; list its elements with `sorted(...)`"
        elif isinstance(got, (ListOf, DequeOf, TupleOf)) and isinstance(want, (ListOf, DequeOf, TupleOf)) and type(got) is not type(want):
            advice = f"; convert it with `{runtime_class(want)}(...)`"
        elif isinstance(got, DictOf) and got.filling and same(unfilled(got), want):
            advice = "; convert it with `dict(...)`"
        elif isinstance(got, (SeqView, MapView)):
            advice = "; a read-only value must be copied before it is returned or stored"
        self.report("S410", expr, f"expected `{show(want)}`, got `{show(got)}`{advice}", fix)

    # --- iterables ----------------------------------------------------------------------------------

    def _is_iterator_call(self, expr: ast.Call) -> bool:
        if isinstance(expr.func, ast.Name):
            return expr.func.id in table.ITERATOR_FUNCTIONS and self.is_builtin(expr.func.id)
        if not isinstance(expr.func, ast.Attribute) or expr.func.attr not in table.ITERATOR_METHODS or expr.args:
            return False
        value, name = expr.func.value, expr.func.attr
        if not any(name in r.methods for r in self.module.records.values()) and not any(name in e.methods for e in self.module.enums.values()):
            return True
        ty = self.peek(value) if isinstance(value, ast.Name) else self.infer(value)
        if not isinstance(value, ast.Name):
            self.settled[value] = ty                            # whoever looks at the call next gets the same
        return name not in self.methods_of(plain(ty))

    def peek(self, expr: ast.Name) -> Ty:
        for scope in reversed(self.scopes):
            if expr.id in scope:
                return scope[expr.id] or UNKNOWN
        return self.declared.get(expr.id, UNKNOWN)

    def iterable(self, expr: ast.expr, ordered: bool = True) -> Ty:
        """The element type of an iterable form. `ordered`: the order of the elements matters."""
        if isinstance(expr, ast.Call) and self._is_iterator_call(expr):
            return self._iterator(expr)
        ty = self.infer(expr)
        elem = element(ty)
        if elem is None:
            advice = "; test `is not None` first" if NONE in members(ty) else ""
            self.report("S410", expr, f"`{show(ty)}` cannot be iterated{advice}")
            return UNKNOWN
        if ordered and isinstance(ty, SetOf):
            fix = self.wrap(expr, "sorted(", ")", "visit the elements in ascending order") if is_ordered(elem) else None
            self.report("S429", expr, f"the elements of `{show(ty)}` come in an order that changes from run to run", fix)
        return elem

    def _iterator(self, expr: ast.Call) -> Ty:
        if isinstance(expr.func, ast.Attribute):
            base = self.infer(expr.func.value)
            method = table.methods(base).get(expr.func.attr)
            if method is None:
                if not isinstance(base, Unknown):
                    self._no_member(expr.func, base)
                return UNKNOWN
            assert isinstance(method.result, TupleOf)
            return method.result.elem if self.arguments(expr, 0, 0) else UNKNOWN
        assert isinstance(expr.func, ast.Name)
        name, args = expr.func.id, expr.args
        if name == "range":
            if self.arguments(expr, 1, 3):
                for arg in args:
                    self.check(arg, INT)
                if len(args) == 3 and int_literal(args[2]) == 0:
                    self.report("S410", args[2], "the step of `range` cannot be 0")
            return INT
        if name == "enumerate":
            start = next((kw.value for kw in expr.keywords if kw.arg == "start"), None)
            if not self.arguments(expr, 1, 2, ("start",)):
                return UNKNOWN
            for value in (*args[1:], *((start,) if start is not None else ())):
                self.check(value, INT)
            return TupleFix((INT, self.iterable(args[0])))
        if name == "zip":
            if not self.arguments(expr, 2, max(2, len(args)), ("strict",)):
                return UNKNOWN
            return TupleFix(tuple(self.iterable(a) for a in args)) if args else UNKNOWN
        if not self.arguments(expr, 1, 1):
            return UNKNOWN
        source = args[0]
        if isinstance(source, ast.Call) and self._is_iterator_call(source):
            if isinstance(source.func, ast.Name) and source.func.id != "range":
                self.report("S410", source, f"`{source.func.id}(...)` cannot be reversed; reverse a list")
            return self.iterable(source)
        return self.iterable(source)

    def elements(self, expr: ast.expr, want: Ty | None = None, ordered: bool = True) -> Ty:
        """The element type of an argument that is consumed at once: an iterable form or a generator expression."""
        if isinstance(expr, ast.GeneratorExp):
            with self.comprehension(expr.generators, ordered):
                if want is not None:
                    self.check(expr.elt, want)
                    return want
                return self.infer(expr.elt)
        if want is not None and isinstance(expr, (ast.List, ast.Tuple, ast.Set)) and self._spread(expr) is None:
            for elt in expr.elts:
                self.check(elt, want)
            self.expr_types[expr] = ListOf(want) if isinstance(expr, ast.List) else \
                TupleOf(want) if isinstance(expr, ast.Tuple) else SetOf(want)
            return want
        elem = self.iterable(expr, ordered)
        if want is not None and not is_subtype(elem, want):
            self.report("S410", expr, f"expected elements of type `{show(want)}`, got `{show(elem)}`")
            return want
        return elem

    # --- calls --------------------------------------------------------------------------------------

    def arguments(self, expr: ast.Call, low: int, high: int, keywords: tuple[str, ...] = ()) -> bool:
        """Check the shape of a call to a builtin operation."""
        unknown = [kw.arg for kw in expr.keywords if kw.arg not in keywords]
        name = self.text(expr.func)
        if unknown:
            self.report("S415", expr, f"`{name}` has no keyword argument `{unknown[0]}` in the subset")
            return False
        given = len(expr.args)
        if given == high and "start" in (kw.arg for kw in expr.keywords):       # the only one that has a position too
            self.report("S415", expr, f"`{name}` gets two values for `start`")
            return False
        if low <= given <= high:
            return True
        count = str(low) if low == high else f"{low} to {high}"
        self.report("S415", expr, f"`{name}` takes {count} positional argument{'s' if count != '1' else ''}, not {given}")
        return False

    def call(self, expr: ast.Call, statement: bool = False) -> Ty:
        """The result of a call. `statement` marks the positions in which a procedure may be called."""
        func = expr.func
        if isinstance(func, ast.Attribute):
            return self._method_call(expr, func, statement)
        generic = self._generic_class(func)
        if generic is not None:
            return self.construct(expr, generic)
        if not isinstance(func, ast.Name):
            self.report("S417", expr, "only named functions and methods can be called")
            self._infer_arguments(expr)
            return UNKNOWN
        name = func.id
        if self.is_variable(name) or name in self.module.constants:
            ty = self.infer(func)
            if isinstance(ty, Fn):
                return self._call_function_value(expr, ty)
            if not isinstance(ty, Unknown):
                self.report("S417", expr, f"`{name}` has type `{show(ty)}`, not a function type")
        elif name in self.module.functions:
            return self.call_function(expr, self.module.functions[name], statement)
        elif name in self.module.records and self.module.records[name].abstract:
            self.report("S415", expr, f"`{name}` is abstract, so it has no objects of its own; use a subclass")
        elif name in self.module.records:
            return self.construct(expr, self.module.records[name])
        elif name in self.module.enums:
            self.reporter.later(expr, f"finding a member with `{name}(...)`", "use `match` on the value")
        elif name in self.module.newtypes:
            if self.arguments(expr, 1, 1):
                self.check(expr.args[0], self.module.newtypes[name].base)
            return self.module.newtypes[name]
        elif name in self.module.capabilities:
            self.report("S406", expr, f"the host makes a `{name}` and passes it in; take it as a parameter")
        elif name in self.module.exceptions:
            self.report("S422", expr, f"an exception is created only in `raise {name}(...)`")
        elif self.is_builtin(name) and self.module.vocabulary.get(name) in CHANGING:
            return self._changes(expr, self.module.vocabulary[name], statement)
        elif self.is_builtin(name):
            handler: Any = getattr(self, f"_call_{self.module.vocabulary.get(name, name)}")
            result: Ty = handler(expr)
            return result
        elif (word := self.module.vocabulary.get(name)) in ("old", "done", "calls", "implies", "same", "is_heap"):
            return self._specification_call(expr, word)
        elif self.module.vocabulary.get(name) in ("forall", "exists"):
            return self._everything(expr)
        elif name not in self.module.unsupported:
            self.infer(func)
        self._infer_arguments(expr)
        return UNKNOWN

    def _infer_arguments(self, expr: ast.Call) -> None:
        for arg in (*expr.args, *(kw.value for kw in expr.keywords)):
            if not isinstance(arg, (ast.Lambda, ast.GeneratorExp)):
                self.infer(arg)

    def _call_function_value(self, expr: ast.Call, fn: Fn) -> Ty:
        if expr.keywords or len(expr.args) != len(fn.params):
            self.report("S415", expr, f"`{self.text(expr.func)}` takes {len(fn.params)} positional arguments")
            self._infer_arguments(expr)
            return fn.result
        for arg, ty in zip(expr.args, fn.params, strict=True):
            self.check(arg, ty)
        return fn.result

    def call_function(self, expr: ast.Call, fn: Function, statement: bool, receiver: ast.expr | None = None) -> Ty:
        fn = self.module.functions.get(fn.origin or "", fn)
        if fn.generic and fn.supported:
            chosen = self._instance_for(expr, fn)
            if chosen is None:
                unknown = {t: UNKNOWN for t in fn.types if isinstance(t, Var)}
                self.bind_arguments(expr, fn.name, [replace(p, ty=substitute(p.ty, unknown)) for p in fn.params])
                return UNKNOWN
            fn = chosen
            assert isinstance(expr.func, ast.Name)
            expr.func.id = fn.name                              # from here on, this is an ordinary call
        self.calls.setdefault(self.function_name, set()).add(fn.name)
        if not fn.supported:
            self._infer_arguments(expr)
            return UNKNOWN
        if fn.procedure:
            self.procedure_position(expr, fn.name, statement, fn.effect)
        if fn.is_async and expr not in self.awaited and not self.ghost:
            self.report("S131", expr, f"`{fn.name}` is async: await the call, or write it in `gather` or `gather_all`")
        if fn.is_async:
            self.awaited.discard(expr)
        if fn.ghost and not self.ghost:
            self.report("S424", expr, f"a call of the lemma `{fn.name}` belongs in a proof block: write `if SPEC:` above it" if fn.lemma else
                        f"the ghost function `{fn.name}` can only be used in specifications and proofs")
        if fn.invariant and not self.ghost:
            self.report("S424", expr, f"the class invariant `{fn.name}` can only be used in specifications and proofs")
        self.may_raise(fn.name, expr in self.awaited)
        if self.in_finally:
            self.quiet.append((fn.name, expr, "S423", f"`{fn.name}` can raise, and an exception raised in `finally` would replace the one in flight"))
        params = fn.params if receiver is None else fn.params[1:]
        self.bind_arguments(expr, fn.name, params, defaults_of(fn))
        return fn.result

    def _instance_for(self, expr: ast.Call, fn: Function) -> Function | None:
        """The instance of a generic function that fits the arguments of a call."""
        return self._instance(expr, fn, *self._solve(expr, fn.params, fn.types))

    def _solve(self, expr: ast.Call, wanted: Sequence[ParamInfo], variables: Collection[Ty]) -> tuple[Solution, bool]:
        """What the arguments of a call say about type parameters, and whether an argument has no known type."""
        names = {p.name: p.ty for p in wanted}
        given = [(p.ty, a) for p, a in zip((p for p in wanted if not p.keyword_only), expr.args)]
        given += [(names[k.arg], k.value) for k in expr.keywords if k.arg in names]
        solution = Solution()
        unknown = False
        with self.reporter.captured(), self.under(self.state):
            for want, arg in given:
                if not isinstance(want, Fn):
                    ty = self.infer(arg) if not isinstance(arg, (ast.Lambda, ast.GeneratorExp)) else UNKNOWN
                    unknown = unknown or ty == UNKNOWN
                    solution.match(want, ty)
            for want, arg in given:
                if isinstance(want, Fn):
                    known = solution.bindings()
                    params = [self.annotations.ensure(substitute(p, known), arg) for p in want.params]
                    own = self.module.functions.get(arg.id) if isinstance(arg, ast.Name) and not self.is_variable(arg.id) else None
                    if own is not None and own.types == ():
                        solution.match(want, Fn(tuple(p.ty for p in own.params), own.result))
                    elif not any((parameters(p) & {*variables}) - known.keys() for p in want.params):
                        solution.match(want.result, self.function_value(arg, params, None))
        return solution, unknown

    def _instance(self, expr: ast.expr, fn: Function, solution: Solution, unknown: bool = False) -> Function | None:
        types = self._chosen(expr, fn.name, [t for t in fn.types if isinstance(t, Var)], solution, unknown)
        if types is None:
            return None
        if types == fn.types:
            return fn
        name = instance_name(fn.name, types)
        if name not in self.module.functions:
            if len(name) > LONGEST_INSTANCE:
                self.reporter.later(expr, f"`{fn.name}` for a type of this size", "its type arguments must not grow from one call to the next")
                return None
            with self.reporter.captured() as wrong:
                made = self.annotations.instance(fn, name, types)
            self.module.functions[name] = made
            self.calls[name] = {fn.name}                        # its proof is the one of the generic function
            self.instances.append((expr, made, wrong))
        return self.module.functions[name]

    def _chosen(self, expr: ast.expr, name: str, variables: Sequence[Var], solution: Solution, unknown: bool) -> tuple[Ty, ...] | None:
        """The types that the type parameters of a function or a class stand for in one use."""
        found = solution.bindings()
        types = tuple(found.get(v, UNKNOWN) for v in variables)
        for variable, ty in zip(variables, types, strict=True):
            if ty == UNKNOWN:
                if not unknown:
                    advice = f"write `{name}[...](...)`" if name in self.module.records else "annotate an argument"
                    self.report("C408", expr, f"this use of `{name}` does not say what `{variable.name}` is; {advice}")
                return None
            wrong = unfit(ty, variable, name)
            if wrong is not None:
                self.report(wrong[0], expr, wrong[1])
                return None
        return types

    def construct(self, expr: ast.Call, info: RecordInfo, want: Record | None = None) -> Ty:
        """A new object. The type arguments of a generic class are written, expected, or follow from the arguments."""
        if info.generic:
            ty: Ty = UNKNOWN
            if isinstance(expr.func, ast.Subscript):
                ty = self.annotations.value_type(expr.func)
            elif want is not None:
                ty = want
            elif (types := self._chosen(expr, info.name, info.params, *self._solve(expr, info.fields, info.params))) is not None:
                ty = self.annotations.class_for(info, types, expr)
            if not isinstance(ty, Record):
                unknown = {p: UNKNOWN for p in info.params}
                self.bind_arguments(expr, info.name, [replace(f, ty=substitute(f.ty, unknown)) for f in info.fields])
                return UNKNOWN
            info = self.module.records[ty.name]
        assert not info.plain or expr in self.complete, "only the end of `__init__` makes the object"
        self.bind_arguments(expr, info.ty.cls, info.fields, field_defaults(info.node))
        return info.ty

    def expected_object(self, expr: ast.Call, want: Ty) -> Ty | None:
        """An object of a generic class, if `expr` makes one: `want` can say what its type arguments are."""
        info = self._generic_class(expr.func)
        if info is None:
            return None
        ty = self.expr_types[expr] = self.construct(expr, info, next((m for m in members(want) if isinstance(m, Record) and m.cls == info.name), None))
        return ty

    def _generic_class(self, func: ast.expr) -> RecordInfo | None:
        """The generic class that `Stack(...)` or `Stack[int](...)` makes an object of."""
        name = func.value if isinstance(func, ast.Subscript) else func
        info = self.module.records.get(name.id) if isinstance(name, ast.Name) and not self.is_variable(name.id) else None
        return info if info is not None and info.generic else None

    def procedure_position(self, expr: ast.Call, name: str, statement: bool, effect: bool = False, builtin: bool = False) -> None:
        what = "has an effect" if effect else "changes its argument"
        if self.ghost:
            self.report("S424", expr, f"`{name}` {what}; specifications and proofs cannot")
        elif not statement and not (expr in self.first if builtin else self.first.get(expr)):
            self.report("S416", expr, f"`{name}` {what}, but Python evaluates something else of this statement before it; "
                                      f"give the call a statement of its own")

    def bind_arguments(self, expr: ast.Call, name: str, params: Sequence[ParamInfo], defaults: Mapping[str, ast.expr] | None = None) -> None:
        """Match arguments with parameters and check each one (S415). `defaults`: what the others are."""
        positional = [p for p in params if not p.keyword_only]
        if len(expr.args) > len(positional):
            self.report("S415", expr, f"`{name}` takes at most {len(positional)} positional arguments, not "
                                      f"{len(expr.args)}")
        bound: dict[str, ast.expr] = {}
        for param, arg in zip(positional, expr.args):
            bound[param.name] = arg
        by_name = {p.name: p for p in params if not p.positional_only}
        for kw in expr.keywords:
            if kw.arg is None:
                continue
            if kw.arg not in by_name:
                self.report("S415", kw.value, f"`{name}` has no parameter `{kw.arg}`")
                self.infer(kw.value)
            elif kw.arg in bound:
                self.report("S415", kw.value, f"`{name}` gets two values for `{kw.arg}`")
            else:
                bound[kw.arg] = kw.value
        missing = [p.name for p in params if p.name not in bound and not p.has_default]
        if missing:
            self.report("S415", expr, f"`{name}` needs a value for {', '.join(f'`{m}`' for m in missing)}")
        self._calls_in((d for n, d in (defaults or {}).items() if n not in bound), set())
        types = {p.name: p for p in params}
        for param_name, arg in bound.items():
            self._argument(arg, types[param_name])

    def _calls_in(self, defaults: Iterable[ast.expr], seen: set[str]) -> None:
        """The function that is checked calls what the defaults call, also those of the objects that they make."""
        for name in [n.id for d in defaults for n in ast.walk(d) if isinstance(n, ast.Name)]:
            if name in self.module.functions:
                self.calls.setdefault(self.function_name, set()).add(name)
                self.may_raise(name)
            elif name in self.module.records and name not in seen:
                seen.add(name)
                if self.module.records[name].plain:
                    self.calls.setdefault(self.function_name, set()).add(f"{name}.__init__")
                    self.may_raise(f"{name}.__init__")
                self._calls_in(field_defaults(self.module.records[name].node).values(), seen)

    def _argument(self, arg: ast.expr, param: ParamInfo) -> None:
        want = param.ty
        if isinstance(arg, ast.Name) and self.starts.is_open(arg):
            self.starts.wants(arg.id, want)
        if param.mode == "mut":
            self._mutable_argument(arg, want)
        elif isinstance(want, Fn):
            self.function_value(arg, want.params, want.result)
        elif isinstance(want, (SeqView, MapView)):
            if isinstance(arg, (ast.List, ast.Tuple, ast.ListComp)) and isinstance(want, SeqView):
                self.check(arg, ListOf(want.elem) if not isinstance(arg, ast.Tuple) else TupleOf(want.elem))
            elif isinstance(arg, (ast.Dict, ast.DictComp)) and isinstance(want, MapView):
                self.check(arg, DictOf(want.key, want.value))
            else:
                got = self.infer(arg)
                if not fits_argument(got, want):
                    advice = "; a deque has no slices, so convert it with `tuple(...)`" if isinstance(got, DequeOf) and isinstance(want, SeqView) else ""
                    self.report("S410", arg, f"expected `{show(want)}`, got `{show(got)}`{advice}")
        else:
            self.check(arg, want)

    def _mutable_argument(self, arg: ast.expr, want: Ty) -> None:
        if not self.is_place(arg) and not (isinstance(arg, ast.Name) and arg.id in self.module.constants):
            self.report("S415", arg, f"a `Mut[{show(want)}]` parameter changes its argument, so the argument must be a "
                                     f"variable or an element of one")
            self.check(arg, want)
            return
        got = self.infer(arg)
        if not same(got, want) and not (isinstance(want, Union) and all(m in want.members for m in members(got))):
            self.report("S410", arg, f"expected exactly `{show(want)}` for a `Mut` parameter, got `{show(got)}`")
        self.changes_below(arg)

    def changes_below(self, place: ast.expr) -> None:
        """What was known about the fields of an object that a call can change is void."""
        path = self.path(place)
        if path is not None:
            self.state = self.state.forget(((*path, BELOW),))

    def is_place(self, expr: ast.expr) -> bool:
        """A variable, or a path of fields and indices from one."""
        while isinstance(expr, (ast.Attribute, ast.Subscript)):
            if expr in self.meant or isinstance(expr, ast.Subscript) and isinstance(expr.slice, ast.Slice):
                return False
            expr = expr.value
        return isinstance(expr, ast.Name) and self.is_variable(expr.id)

    def function_value(self, expr: ast.expr, params: Sequence[Ty], want: Ty | None) -> Ty:
        """Check a function given as an argument (S417). Returns its result type."""
        match expr:
            case ast.Lambda(args=args, body=body):
                names = [a.arg for a in args.posonlyargs + args.args]
                if len(names) != len(params) or args.kwonlyargs or args.defaults:
                    self.report("S415", expr, f"this function is called with {len(params)} positional arguments")
                    return want or UNKNOWN
                with self.scope(dict(zip(names, params, strict=True))):
                    if want is None:
                        return self.infer(body)
                    self.check(body, want)
                    return want
            case ast.Name(id=name) if name in self.module.functions and not self.is_variable(name):
                fn = self.module.functions[name]
                fn = self.module.functions.get(fn.origin or "", fn)
                if fn.generic and fn.supported:
                    solution = Solution()
                    for own, given in zip(fn.params, params):
                        solution.match(own.ty, given)
                    chosen = self._instance(expr, fn, solution, UNKNOWN in params)
                    if chosen is None:
                        return want or UNKNOWN
                    fn = chosen
                name = expr.id = fn.name
                self.calls.setdefault(self.function_name, set()).add(name)
                self.mentions.append((self.function_name, name, expr))
                return self._named_function_value(expr, fn, fn.params, params, want)
            case ast.Name(id=name) if self.is_variable(name):
                ty = self.infer(expr)
                if isinstance(ty, Fn):
                    return self._function_types(expr, ty.params, ty.result, params, want)
            case ast.Name(id=name) if name in table.UNARY and self.is_builtin(name) and len(params) == 1:
                return self._unary_function_value(expr, name, params[0], want)
            case ast.Attribute():
                return self._bound_method_value(expr, params, want)
            case ast.Name(id=name) if self.is_builtin(name):
                self.report("S417", expr, f"`{name}` cannot be passed as a function value; call it in a lambda")
                return want or UNKNOWN
            case _:
                self.infer(expr)
        self.report("S417", expr, "expected a function: a lambda, a top-level function, or a method that changes nothing")
        return want or UNKNOWN

    def _named_function_value(self, expr: ast.expr, fn: Function, own: Sequence[ParamInfo], params: Sequence[Ty],
                              want: Ty | None) -> Ty:
        if not fn.supported:
            return UNKNOWN
        if fn.effect or any(p.mode != "ro" for p in own) or fn.lemma or (fn.ghost or fn.invariant) and not self.ghost:
            reason = "has an effect" if fn.effect else "is a lemma" if fn.lemma else "is part of a specification" if (fn.ghost or fn.invariant) and not self.ghost \
                else "changes or takes over its argument"
            self.report("S417", expr, f"`{fn.name}` {reason}, so it cannot be passed as a function value")
            return fn.result
        if any(p.keyword_only for p in own):
            self.report("S417", expr, f"`{fn.name}` has keyword-only parameters, and a function value is called by position; use a lambda")
            return fn.result
        if not self._is_found_at_once(expr):
            self.quiet.append((fn.name, expr, "S417", f"`{fn.name}` raises an exception, and Python finds the object before the first call; call it in a lambda"))
        call = self._as_lambda(expr, len(params))
        if fn.partial:
            if not self._is_found_at_once(expr):
                self.report("S417", expr, f"`{fn.name}` has a precondition, and Python finds the object before the first call; call it in a lambda")
            self.meant[expr] = call
            return self.function_value(call, params, want)
        with self.reporter.captured() as found:
            self.function_value(call, params, want)
        if not found:
            self.failing[expr] = fn.name, call
        return self._function_types(expr, [p.ty for p in own], fn.result, params, want)

    def _is_found_at_once(self, expr: ast.expr) -> bool:
        """Whether a function, or the object of a method, is found without anything that can fail."""
        found = expr.value if isinstance(expr, ast.Attribute) else expr
        while isinstance(found, ast.Attribute) and found not in self.meant:
            found = found.value
        return isinstance(found, ast.Name)

    def _as_lambda(self, expr: ast.expr, count: int) -> ast.Lambda:
        """`lambda x: f(x)` for `f`. That a function value does not fail is proved for the calls in a lambda."""
        names = [f"x{i}" if count > 1 else "x" for i in range(count)]
        names = [n if all(not isinstance(part, ast.Name) or part.id != n for part in ast.walk(expr)) else f"{n}_" for n in names]
        call = ast.Call(copy.deepcopy(expr), [ast.Name(n, ast.Load()) for n in names], [])
        made = ast.Lambda(ast.arguments([], [ast.arg(n) for n in names], None, [], [], None, []), call)
        placed(made, expr)
        return made

    def _function_types(self, expr: ast.expr, own: Sequence[Ty], result: Ty, params: Sequence[Ty],
                        want: Ty | None) -> Ty:
        fits = len(own) == len(params) and all(fits_argument(p, q) for p, q in zip(params, own, strict=True))
        if not fits or (want is not None and not is_subtype(result, want)):
            expected = Fn(tuple(params), want if want is not None else result)
            self.report("S410", expr, f"expected `{show(expected)}`, got `{show(Fn(tuple(own), result))}`")
        return result

    def _unary_function_value(self, expr: ast.expr, name: str, param: Ty, want: Ty | None) -> Ty:
        sized = param == STR or isinstance(param, (ListOf, DequeOf, DictOf, SetOf, TupleOf, TupleFix))
        ok = {"len": sized, "abs": param == INT, "int": param in (INT, BOOL), "str": param in (BOOL, STR)}[name]
        result = STR if name == "str" else INT
        if (name, param) in (("int", STR), ("str", INT)):
            self.meant[expr] = call = self._as_lambda(expr, 1)
            return self.function_value(call, [param], want)
        if not ok and param != UNKNOWN or (want is not None and not is_subtype(result, want)):
            self.report("S410", expr, f"`{name}` cannot be applied to `{show(param)}` here")
        return result

    def _bound_method_value(self, expr: ast.Attribute, params: Sequence[Ty], want: Ty | None) -> Ty:
        base = self.infer(expr.value)
        if isinstance(base, Unknown):
            return want or UNKNOWN
        fn = self.methods_of(base).get(expr.attr)
        if fn is not None and fn.attribute:
            self.infer(expr)
            self.report("S417", expr, f"the property `{expr.attr}` is a value, not a function")
            return want or UNKNOWN
        if fn is not None and not fn.static:
            self.calls.setdefault(self.function_name, set()).add(fn.name)
            self.mentions.append((self.function_name, fn.name, expr))
            if fn.params and fn.params[0].mode != "ro":
                self.report("S417", expr, f"`{expr.attr}` changes its object, so it cannot be passed as a function value")
                return fn.result
            return self._named_function_value(expr, fn, fn.params[1:], params, want)
        if isinstance(base, Cap):
            self.report("S417", expr, "a method of a capability has an effect, so it cannot be passed as a function value")
            return want or UNKNOWN
        method = table.methods(base).get(expr.attr)
        if method is None:
            self._no_member(expr, base)
            return UNKNOWN
        if method.procedure or expr.attr in table.ITERATOR_METHODS or any(p.kind != "value" for p in method.params):
            self.report("S417", expr, f"`{expr.attr}` cannot be passed as a function value")
            return method.result
        if method.partial:
            if not self._is_found_at_once(expr):
                self.report("S417", expr, f"`{expr.attr}` can fail, and Python finds the object before the first call; call it in a lambda")
            self.meant[expr] = call = self._as_lambda(expr, len(params))
            return self.function_value(call, params, want)
        if method.copies:
            self.require_copyable(expr, base)
        own = [p.ty for p in method.params if not p.optional]
        return self._function_types(expr, own, method.result, params, want)

    def methods_of(self, ty: Ty) -> Mapping[str, Function]:
        """The methods that the module defines for a class with fields or members."""
        return self.module.records[ty.name].methods if isinstance(ty, Record) else self.module.enums[ty.name].methods \
            if isinstance(ty, Choice) else {}

    def _class_method(self, func: ast.Attribute) -> Function | None:
        """The method that `Money.parse` names, if `Money` is a class."""
        if not isinstance(func.value, ast.Name) or self.is_variable(func.value.id):
            return None
        info = self.module.records.get(func.value.id) or self.module.enums.get(func.value.id)
        return info.methods.get(func.attr) if info is not None else None

    def _method_call(self, expr: ast.Call, func: ast.Attribute, statement: bool) -> Ty:
        if func.attr == NEW:                                       # the end of an `__init__`
            missing = [a.id for a in expr.args if isinstance(a, ast.Name) and a.id not in self.state.assigned]
            if missing:
                self.report("S402", expr, f"`{missing[0]}` may have no value when `__init__` ends here")
                return UNKNOWN
            self.meant[expr] = made = ast.copy_location(ast.Call(func.value, expr.args, []), expr)
            self.complete.add(made)
            return self.infer(made)
        named = self._class_method(func)
        if named is not None and named.static:
            return self.call_function(expr, named, statement)
        if named is not None:
            assert isinstance(func.value, ast.Name)
            self.report("S414", func, f"`{func.attr}` needs an object: write `x.{func.attr}(...)` for a `{func.value.id}`, or mark it `@staticmethod`")
            self._infer_arguments(expr)
            return UNKNOWN
        if self._is_iterator_call(expr):
            if expr in self.like_sets:
                self.meant[expr] = made = ast.copy_location(ast.Call(ast.copy_location(ast.Name("set", ast.Load()), expr), [func.value], []), expr)
                return self.infer(made)
            ty = self._iterator(expr)
            if ty != UNKNOWN:
                self._iterator_as_value(expr)
            return UNKNOWN
        if self.starts.shapes:
            self.starts.called(func.value, func.attr, expr.args, self.infer, self.iterable)
        base = self.infer(func.value)
        if (own := self.methods_of(base).get(func.attr)) is not None:
            return self._own_method(expr, func, own, statement)
        if expr.args and isinstance(expr.args[0], ast.Slice):
            return self._change_slice(expr, func.value, expr.args[0], base, statement)
        if isinstance(base, Cap) and func.attr in self.module.capabilities[base.name].methods:
            return self.call_function(expr, self.module.capabilities[base.name].methods[func.attr], statement, receiver=func.value)
        if self.each_has(base, func.attr):
            if self.path(func.value) is None:
                self._infer_arguments(expr)
            return self.by_class(expr, func.value, base, lambda x: ast.Call(ast.Attribute(x, func.attr, ast.Load()),
                                                                            copy.deepcopy(expr.args), copy.deepcopy(expr.keywords)))
        method = table.methods(base).get(func.attr)
        if method is None:
            if not isinstance(base, Unknown):
                self._no_member(func, base)
            self._infer_arguments(expr)
            return UNKNOWN
        if method.procedure:
            self.procedure_position(expr, func.attr, statement, builtin=True)
            if not self.is_place(func.value) and not self.ghost:
                self.report("S415", func, f"`{func.attr}` changes its receiver, so the receiver must be a variable or "
                                          f"an element of one")
        if func.attr in ("index", "count", "remove") and (name := self._without_equality(base)) is not None:
            self.report("S411", expr, f"`{name}` has an `__init__` and no equality, so `{func.attr}` would look for the same object")
        if func.attr == "get" and (view := self._looked_up(expr, func.value, base)) is not None:
            return self.infer(view)
        if method.copies and func.attr == "get" and not table.copy_is_safe(base):
            self._shares(expr, f"the result would be a second reference to a mutable value of `{show(base)}`; "
                               f"test `in` first and use the index form")
        elif method.copies:
            self.require_copyable(expr, base)
        self._method_arguments(expr, method)
        if method.accepts_none and len(expr.args) == 2:
            assert isinstance(base, (DictOf, MapView))
            return union((base.value, NONE)) if is_none(expr.args[1]) else base.value
        if isinstance(base, DequeOf) and func.attr in ("popleft", "appendleft"):
            first = ast.copy_location(ast.Constant(0), expr)
            made = ast.Call(ast.Attribute(func.value, "pop" if func.attr == "popleft" else "insert", ast.Load()), [first, *expr.args], [])
            placed(made, expr)
            self.meant[expr] = made
            self.expr_types |= {first: INT, made: method.result}
        if func.attr == "sort" and not expr.keywords and isinstance(base, ListOf):
            self._require_ordered(expr, base.elem)
        return method.result

    def _looked_up(self, expr: ast.Call, source: ast.expr, base: Ty) -> ast.expr | None:
        """`d.get(k, [])` as `d[k] if k in d else []`, where the value can change: so it is a view of the dictionary."""
        if not isinstance(base, (DictOf, MapView)) or isinstance(base, DictOf) and base.filling or table.copy_is_safe(base) or expr.keywords or len(expr.args) not in (1, 2):
            return None
        key, *rest = expr.args
        other = rest[0] if rest else ast.Constant(None)
        if not self.is_place(source) or not (is_empty(other) or is_none(other) or isinstance(other, ast.Name)) \
                or any(isinstance(n, ast.Call) or n in self.meant for part in (source, key) for n in ast.walk(part)):
            return None
        made = ast.IfExp(ast.Compare(key, [ast.In()], [source]), ast.Subscript(source, key, ast.Load()), other)
        placed(made, expr)
        self.meant[expr] = made
        return made

    def _own_method(self, expr: ast.Call, func: ast.Attribute, fn: Function, statement: bool) -> Ty:
        if fn.static:
            self.report("S414", func, f"`{fn.name}` is static; call it as `{fn.name}(...)`")
            self._infer_arguments(expr)
            return UNKNOWN
        if fn.attribute:
            self.report("S414", func, f"`{func.attr}` is a property; write it without parentheses")
            self._infer_arguments(expr)
            return UNKNOWN
        changes = any(p.mode == "mut" for p in fn.params[:1])
        if changes and not self.ghost and not self.is_place(func.value):
            self.report("S415", func, f"`{func.attr}` changes its receiver, so the receiver must be a variable, a field or "
                                      f"an element of one")
        result = self.call_function(expr, fn, statement, receiver=func.value)
        if changes:
            self.changes_below(func.value)
        return result

    # --- coroutines ---------------------------------------------------------------------------------

    def _run(self, expr: ast.Call) -> Ty:
        """The result of `await expr`, or of `expr` as a child of `gather`."""
        word = self.module.vocabulary.get(expr.func.id) if isinstance(expr.func, ast.Name) else None
        if word == "gather":
            result: Ty = TupleFix(tuple(self._run(child) if isinstance(child, ast.Call) else UNKNOWN for child in expr.args))
        elif word == "gather_all":
            result = self._run_all(expr)
        else:
            self.awaited.add(expr)
            result = self.call(expr, statement=True)
            if expr in self.awaited and result != UNKNOWN:
                self.report("S131", expr, f"`{self.text(expr.func)}` is not async, so there is nothing to await")
        if expr in self.meant:
            self.reporter.later(expr, "awaiting a method of a union", "narrow it with `isinstance` or `match`")
        self.expr_types[expr] = result
        return result

    def _run_all(self, expr: ast.Call) -> Ty:
        for kw in expr.keywords:
            self.check(kw.value, union((INT, NONE)))
        source = expr.args[0]
        assert isinstance(source, ast.GeneratorExp) and isinstance(source.elt, ast.Call)
        with self.comprehension(source.generators):
            result = self._run(source.elt)
        fn = self._callee(source.elt)
        if fn is None and result != UNKNOWN:
            self.reporter.later(source.elt, "`gather` or `gather_all` inside `gather_all`", "write an async function for one element")
        elif fn is not None and any(p.mode != "ro" for p in fn.params):
            self.reporter.later(source.elt, "`Mut` and `Own` arguments inside `gather_all`", "return the new values")
        elif fn is not None:
            self._same_functions(source, source.elt, fn)
        return ListOf(result)

    def _same_functions(self, source: ast.GeneratorExp, call: ast.Call, fn: Function) -> None:
        """All calls of a `gather_all` get the same function values."""
        targets = {n.id for g in source.generators for n in ast.walk(g.target) if isinstance(n, ast.Name)}
        params = fn.params[isinstance(call.func, ast.Attribute) and not fn.static:]
        given = [*zip(params, call.args)] + [(p, kw.value) for kw in call.keywords for p in params if p.name == kw.arg]
        for param, arg in given:
            if isinstance(param.ty, Fn) and not isinstance(arg, ast.Lambda) \
                    and any(isinstance(n, ast.Name) and n.id in targets for n in ast.walk(arg)):        # S134 is for lambdas
                self.reporter.later(arg, "a function argument that differs between the calls of `gather_all`",
                                    "pass the values that it needs, and call the function there")

    def _callee(self, expr: ast.Call) -> Function | None:
        """The function or the method of the module that a call names."""
        if isinstance(expr.func, ast.Name):
            return self.module.functions.get(expr.func.id)
        if not isinstance(expr.func, ast.Attribute):
            return None
        base = self.expr_types.get(expr.func.value)
        return self.module.everything.get(f"{base.name}.{expr.func.attr}") if isinstance(base, (Cap, Choice, Record)) \
            else self._class_method(expr.func)

    def _method_arguments(self, expr: ast.Call, method: table.Method) -> None:
        positional = [p for p in method.params if p.name is None]
        required = sum(not p.optional for p in positional)
        named = {p.name: p for p in method.params if p.name is not None}
        if not self.arguments(expr, required, len(positional), tuple(named)):
            self._infer_arguments(expr)
            return
        in_set = isinstance(expr.func, ast.Attribute) and isinstance(self.expr_types.get(expr.func.value), SetOf)
        given = [(p, a) for p, a in zip(positional, expr.args)] + [(named[kw.arg], kw.value) for kw in expr.keywords
                                                                 if kw.arg is not None]
        for param, arg in given:
            if param.kind == "iterable":
                self.elements(arg, param.ty, ordered=not in_set)
            elif param.kind == "key":
                self._require_ordered(arg, self.function_value(arg, (param.ty,), None))
            elif isinstance(param.ty, MapView):
                self._argument(arg, ParamInfo("", param.ty))
            elif not (method.accepts_none and param.optional and is_none(arg)):
                self.check(arg, param.ty)

    def _require_ordered(self, node: ast.expr, ty: Ty) -> None:
        if not is_ordered(ty):
            self.report("S412", node, f"`{show(ty)}` has no order; give a `key` whose result is `int`, `str` or a fixed "
                                      f"tuple of them")

    def _keys_as_sets(self, *operands: ast.expr) -> None:
        """`d.keys()` in `d.keys() - seen` and `wanted <= d.keys()` is like `set(d)`."""
        if self.is_builtin("set"):
            self.like_sets.update(e for e in operands if isinstance(e, ast.Call) and isinstance(e.func, ast.Attribute) and e.func.attr == "keys"
                                  and not e.args and not e.keywords and isinstance(plain(self.infer(e.func.value)), (DictOf, MapView)))

    def _iterator_as_value(self, expr: ast.Call) -> None:
        if isinstance(expr.func, ast.Attribute):
            self.report("S115", expr, f"`.{expr.func.attr}()` is a live view; use it directly in a for, a comprehension or a consuming call")
            return
        self.report("S410", expr, f"`{self.text(expr)}` is an iterator; use it in a `for`, a comprehension, or a call "
                                  f"that consumes it, such as `list(...)`")

    # --- builtin functions ----------------------------------------------------------------------------

    def _call_len(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 1):
            ty = plain(self.infer(expr.args[0]))
            if self.special(expr, "__len__", expr.args[0]) is not None:
                return INT
            sized = isinstance(ty, (ListOf, DequeOf, TupleOf, TupleFix, DictOf, SetOf, SeqView, MapView, Unknown)) or ty == STR
            if not sized:
                advice = "; test `is not None` first" if NONE in members(ty) else ""
                self.report("S410", expr.args[0], f"`{show(ty)}` has no length{advice}")
        return INT

    def _call_abs(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 1):
            self.check(expr.args[0], INT)
        return INT

    def _call_divmod(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 2, 2):
            for arg in expr.args:
                self.check(arg, INT)
        return TupleFix((INT, INT))

    def _call_bisect(self, expr: ast.Call) -> Ty:
        """The place of a value in a sequence that is in order. In one that is not, the result still depends only on the arguments."""
        if self.arguments(expr, 2, 2):
            row = plain(self.infer(expr.args[0]))
            elem = element(row) if isinstance(row, (ListOf, TupleOf, SeqView)) else None
            if elem is None:
                if not isinstance(row, Unknown):
                    self.report("S410", expr.args[0], f"`{self.text(expr.func)}` needs a list or a tuple, not `{show(row)}`")
                self.infer(expr.args[1])
                return INT
            self._require_ordered(expr, elem)
            if not (isinstance(elem, TupleFix) and begins(self.infer(expr.args[1]), elem)):
                self.check(expr.args[1], elem)
        return INT

    _call_bisect_left = _call_bisect_right = _call_bisect

    def _call_min(self, expr: ast.Call) -> Ty:
        return self._extremum(expr)

    def _call_max(self, expr: ast.Call) -> Ty:
        return self._extremum(expr)

    def _extremum(self, expr: ast.Call) -> Ty:
        single = len(expr.args) == 1
        if not expr.args or not self.arguments(expr, 1, len(expr.args), ("key", "default") if single else ("key",)):
            if not expr.args:
                self.report("S415", expr, "expected at least one argument")
            return UNKNOWN
        by_key = any(kw.arg == "key" for kw in expr.keywords)               # ties would show the order
        ty = self.elements(expr.args[0], ordered=by_key) if single else self.common(expr, [self.infer(a) for a in expr.args])
        self._ordered_by(expr, ty)
        default = next((kw.value for kw in expr.keywords if kw.arg == "default"), None)
        if default is None:
            return ty
        if is_none(default):
            return union((ty, NONE))
        self.check(default, ty)
        return ty

    def _ordered_by(self, expr: ast.Call, elem: Ty) -> None:
        key = next((kw.value for kw in expr.keywords if kw.arg == "key"), None)
        if key is None:
            self._require_ordered(expr, elem)
            return
        if not is_value(elem):
            self._shares(expr, f"the result would be a second reference to a mutable `{show(elem)}`")
        self._require_ordered(key, self.function_value(key, (elem,), None))

    def _call_sum(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 2, ("start",)):
            source = expr.args[0]
            elem = plain(self.elements(source, ordered=False))
            if not same(elem, INT):
                fix = self._as_int(source.elt) if elem == BOOL and isinstance(source, ast.GeneratorExp) else None
                advice = "; count with `int(...)`" if elem == BOOL else ""
                self.report("S410", source, f"`sum` adds `int` values, not `{show(elem)}`{advice}", fix)
            for start in (*expr.args[1:], *(kw.value for kw in expr.keywords)):
                self.check(start, INT)
        return INT

    def _call_all(self, expr: ast.Call) -> Ty:
        return self._quantifier(expr)

    def _call_any(self, expr: ast.Call) -> Ty:
        return self._quantifier(expr)

    def _quantifier(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 1):
            source = expr.args[0]
            if isinstance(source, ast.GeneratorExp):
                with self.comprehension(source.generators, ordered=False):
                    self.condition(source.elt)
            else:
                elem = self.iterable(source, ordered=False)
                if not same(elem, BOOL):
                    self.report("C413", source, f"`{self.text(expr.func)}` needs `bool` elements, not `{show(elem)}`; "
                                                f"write the test in a generator expression")
        return BOOL

    def _ordered_elements(self, expr: ast.Call, name: str, advice: str) -> Ty:
        """What is in the list that a function of `bisect` or `heapq` works on."""
        ty = plain(self.infer(expr.args[0]))
        if isinstance(ty, ListOf):
            if not is_ordered(ty.elem):
                self.report("S412", expr, f"`{show(ty.elem)}` has no order; {advice}")
            return ty.elem
        if not isinstance(ty, Unknown):
            self.report("S410", expr.args[0], f"`{name}` needs a list, not `{show(ty)}`")
        return UNKNOWN

    def _changes(self, expr: ast.Call, name: str, statement: bool) -> Ty:
        """`insort(xs, x)`, `heappush(heap, x)`, `heappop(heap)` and `heapify(xs)`: for the later stages, methods of the list."""
        count = 1 if name in ("heappop", "heapify") else 2
        if not self.arguments(expr, count, count):
            return UNKNOWN
        row, *given = expr.args
        if self.starts.shapes:
            self.starts.called(row, CHANGING[name], given, self.infer, self.iterable)
        elem = self._ordered_elements(expr, name, "put `int`, `str` or fixed tuples of them into the list, such as `(priority, number)`")
        self.procedure_position(expr, name, statement, builtin=True)
        if not self.ghost and not self.is_place(row):
            self.report("S415", row, f"`{name}` changes its first argument, which must be a variable, a field or an element of one")
        for x in given:
            self.check(x, elem)
        result = elem if name == "heappop" else NONE
        made = ast.Call(ast.Attribute(row, CHANGING[name], ast.Load()), given, [])
        placed(made, expr)
        self.meant[expr] = made
        self.expr_types[made] = result
        return result

    def _call_sorted(self, expr: ast.Call) -> Ty:
        if not self.arguments(expr, 1, 1, ("key", "reverse")):
            return UNKNOWN
        by_key = any(kw.arg == "key" for kw in expr.keywords)               # ties would show the order
        elem = self.storable(expr.args[0], self.elements(expr.args[0], ordered=by_key))
        self._ordered_by(expr, elem)
        for kw in expr.keywords:
            if kw.arg == "reverse":
                self.check(kw.value, BOOL)
        return ListOf(elem)

    def _call_list(self, expr: ast.Call) -> Ty:
        elem = self._conversion(expr)
        return ListOf(elem) if elem != UNKNOWN else UNKNOWN

    def _call_deque(self, expr: ast.Call) -> Ty:
        elem = self._conversion(expr)
        return DequeOf(elem) if elem != UNKNOWN else UNKNOWN

    def _call_tuple(self, expr: ast.Call) -> Ty:
        elem = self._conversion(expr)
        return TupleOf(elem) if elem != UNKNOWN else UNKNOWN

    def _conversion(self, expr: ast.Call) -> Ty:
        if not expr.args and not expr.keywords:
            return self._empty(expr)
        if not self.arguments(expr, 1, 1):
            return UNKNOWN
        source = expr.args[0]
        elem = self.storable(source, self.elements(source))
        if not isinstance(source, ast.GeneratorExp):
            self.require_copyable(expr, TupleOf(elem))
        return elem

    def _call_set(self, expr: ast.Call) -> Ty:
        if not expr.args and not expr.keywords:
            return self._empty(expr)
        if not self.arguments(expr, 1, 1):
            return UNKNOWN
        elem = self.key(expr.args[0], self.elements(expr.args[0], ordered=False), "an element of a set")
        return SetOf(elem, self.text(expr.func) == "frozenset") if elem != UNKNOWN else UNKNOWN

    _call_frozenset = _call_set

    def _call_defaultdict(self, expr: ast.Call) -> Ty:
        self.report("C408", expr, f"the types of the keys and values are not known here; annotate the variable, such as "
                                  f"`counts: defaultdict[str, int] = {self.text(expr)}`")
        return UNKNOWN

    def _empty_default(self, expr: ast.Call, want: DictOf) -> None:
        made = factory(want.value)
        if not self.arguments(expr, 1, 1) or made is None:
            return
        given = expr.args[0]
        if not isinstance(given, ast.Name) or given.id != made or self.is_variable(made):
            self.report("S410", expr.args[0], f"the default of a `{show(want)}` is `{made}()`, so write `defaultdict({made})`")
        self.meant[expr] = empty = ast.copy_location(ast.Dict([], []), expr)
        self.expr_types[empty] = want

    def _call_dict(self, expr: ast.Call) -> Ty:
        if not expr.args and not expr.keywords:
            return self._empty(expr)
        if not self.arguments(expr, 1, 1):
            return UNKNOWN
        source = expr.args[0]
        if isinstance(source, (ast.Name, ast.Attribute)):
            ty = self.infer(source)
            if isinstance(ty, DictOf) and ty.filling and not table.copy_is_safe(ty):
                self.meant[expr] = given = copy.deepcopy(source)            # both have the same lists, so only one can be used afterwards
                self.infer(given)
                return DictOf(ty.key, ty.value)
            if isinstance(ty, (DictOf, MapView)):
                self.require_copyable(expr, ty)
                return DictOf(ty.key, ty.value)
        elem = self.elements(source)
        if isinstance(elem, TupleFix) and len(elem.items) == 2:
            result = DictOf(self.key(source, elem.items[0]), elem.items[1])
            if not isinstance(source, ast.GeneratorExp):
                self.require_copyable(expr, result)
            return result
        if elem != UNKNOWN:
            self.report("S410", source, f"`dict` needs a mapping or pairs, not elements of type `{show(elem)}`")
        return UNKNOWN

    def _iterator_function(self, expr: ast.Call) -> Ty:
        self._iterator(expr)
        self._iterator_as_value(expr)
        return UNKNOWN

    _call_range = _call_enumerate = _call_zip = _call_reversed = _iterator_function

    def _call_int(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 1):
            ty = plain(self.infer(expr.args[0]))
            if ty not in (INT, BOOL, STR, UNKNOWN):
                self.report("S410", expr.args[0], f"`int` converts `str`, `bool` and `int`, not `{show(ty)}`")
        return INT

    def _call_str(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 0, 1) and expr.args:
            ty = plain(self.infer(expr.args[0]))
            if self.special(expr, "__str__", expr.args[0]) is not None:
                return STR
            if ty not in (INT, BOOL, STR, UNKNOWN):
                self.report("S410", expr.args[0], f"`str` converts `int`, `bool` and `str`, not `{show(ty)}`; build the "
                                                  f"text from its parts")
        return STR

    def _call_ord(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 1):
            self.check(expr.args[0], STR)
        return INT

    def _call_chr(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 1):
            self.check(expr.args[0], INT)
        return STR

    def _call_isinstance(self, expr: ast.Call) -> Ty:
        self._isinstance(expr)
        return BOOL

    def _call_clone(self, expr: ast.Call) -> Ty:
        return self.storable(expr.args[0], self.infer(expr.args[0])) if self.arguments(expr, 1, 1) else UNKNOWN

    def _call_replace(self, expr: ast.Call) -> Ty:
        if len(expr.args) != 1:
            self.report("S415", expr, "`replace` takes one record and the fields to change")
            return UNKNOWN
        ty = self.infer(expr.args[0])
        if not isinstance(ty, Record):
            if ty != UNKNOWN:
                self.report("S410", expr.args[0], f"`replace` needs a record, not `{show(ty)}`")
            return UNKNOWN
        info: RecordInfo = self.module.records[ty.name]
        if info.plain:
            self.report("S410", expr.args[0], f"`replace` needs a data class, and `{ty.name}` has an `__init__`")
        for kw in expr.keywords:
            field = info.field_type(kw.arg or "")
            if field is None:
                self.report("S415", kw.value, f"`{ty.name}` has no field `{kw.arg}`")
            else:
                self.check(kw.value, field)
        given = {kw.arg for kw in expr.keywords}
        shared = next((f.name for f in info.fields if f.name not in given and not is_value(f.ty)), None)
        if shared is not None:
            self._shares(expr, f"the copy would share the mutable field `{shared}` with the original; use `clone(...)` "
                               f"and assign to the fields")
        return ty

    def _call_trace(self, expr: ast.Call) -> Ty:
        self.report("S416", expr, "`trace(...)` must be a statement of its own")
        return UNKNOWN

    def _call_assert_never(self, expr: ast.Call) -> Ty:
        if self.arguments(expr, 1, 1):
            ty = self.infer(expr.args[0])
            if not isinstance(ty, (Never, Unknown)):
                self.report("S420", expr, f"this point can be reached with `{show(ty)}`")
        return NEVER

    # --- specification functions ----------------------------------------------------------------------

    def _specification_call(self, expr: ast.Call, name: str) -> Ty:
        if name == "implies":
            if self.arguments(expr, 2, 2):
                holds, _ = self.condition(expr.args[0])
                with self.under(holds):
                    self.condition(expr.args[1])
            return BOOL
        if name == "same":
            if self.arguments(expr, 2, 2):
                self._equality(expr, expr.args[0], expr.args[1], parts=True)
            return BOOL
        if name == "is_heap":
            if self.arguments(expr, 1, 1):
                self._ordered_elements(expr, name, "a heap holds `int`, `str` or fixed tuples of them")
            return BOOL
        if not self.arguments(expr, 1, 1):
            return UNKNOWN
        arg = expr.args[0]
        if name == "calls":
            return self._history(arg)
        for variable in (n for n in ast.walk(arg) if isinstance(n, ast.Name) and (name == "done" or n.id in self.modes)):
            if any(variable.id in scope for scope in self.scopes):  # `old` and `done` speak about the variables of the function
                self.report("S424", variable, f"`{variable.id}` is another variable here, not the one that `{name}(...)` is about; rename one of them")
        if name == "old":
            if not self.old_allowed:
                self.report("S424", expr, "`old(...)` belongs in `ensures`, in `then=`, and in invariants and proofs; "
                                          "`requires`, `decreases` and the condition of `raises` already speak about the call")
            saved, self.in_old = self.in_old, True
            with self.under(State(self.entry_state.assigned, self.entry_state.narrowed)):
                ty = self.infer(arg)
            self.in_old = saved
            return ty
        if not any(ast.dump(arg) == ast.dump(loop) for loop in self.iterated):
            known = " or ".join(f"`done({self.text(loop)})`" for loop in self.iterated)
            self.report("S424", expr, "`done(...)` takes exactly the expression that an enclosing `for` iterates over"
                                      + (f", so here it is {known}" if known else "; there is no such loop here"))
        elem = self.iterable(arg)
        return STR if self.expr_types.get(arg) == STR else TupleOf(elem)

    def _everything(self, expr: ast.Call) -> Ty:
        """`forall(T, lambda x: P)` and `exists(T, lambda x: P)`"""
        if not self.arguments(expr, 2, 2):
            return BOOL
        kind, claim = expr.args
        ty = self.annotations.quantified_type(kind)
        if not isinstance(claim, ast.Lambda):
            self.report("S424", claim, "write the claim as a lambda: `forall(int, lambda n: ...)`")
            return BOOL
        self.expr_types[kind] = ty
        self.unbounded.setdefault(self.function_name, expr)
        self.function_value(claim, [ty], BOOL)
        return BOOL

    def _history(self, arg: ast.expr) -> Ty:
        """`calls(warehouse.dispatch)`"""
        owner = self.declared.get(arg.value.id) if isinstance(arg, ast.Attribute) and isinstance(arg.value, ast.Name) \
            and arg.value.id in self.modes and not any(arg.value.id in scope for scope in self.scopes) else None
        if not isinstance(arg, ast.Attribute) or not isinstance(owner, Cap):
            self.report("S424", arg, "`calls(...)` takes a method of a capability parameter, as in `calls(http.get)`")
            return UNKNOWN
        method = self.module.capabilities[owner.name].methods.get(arg.attr)
        if method is None:
            self.report("S401", arg, f"`{owner.name}` has no method `{arg.attr}`")
            return UNKNOWN
        if not self.old_allowed or self.in_old or self.function_name.startswith(f"{owner.name}."):
            self.report("S424", arg, "`calls(...)` is what the function has done so far; it belongs in `ensures`, in `then=`, and in "
                                     "invariants and proofs, outside `old(...)`, and not in the contract of a capability")
        if any(p.keyword_only for p in method.params):
            self.report("S424", arg, f"`{method.name}` has a keyword-only parameter, so its calls cannot be written as tuples")
            return UNKNOWN
        self.module.records.setdefault(f"{method.name}.Call", calls_info(method))
        return TupleOf(record_of_calls(method))


_SYMBOLS: dict[type[ast.operator], str] = {
    ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%", ast.Pow: "**", ast.BitOr: "|",
    ast.BitAnd: "&", ast.BitXor: "^", ast.LShift: "<<", ast.RShift: ">>", ast.Div: "/", ast.MatMult: "@",
}


def _symbol(op: ast.operator) -> str:
    return _SYMBOLS[type(op)]
