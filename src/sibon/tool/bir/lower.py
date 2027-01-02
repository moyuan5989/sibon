"""Translation from the typed syntax tree to BIR, in CPython's evaluation order."""
from __future__ import annotations

import ast
from collections.abc import Callable, Collection, Generator, Iterable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import replace
from typing import Literal

from sibon.tool.bir import ir
from sibon.tool.bir.aliases import follow
from sibon.tool.source import SourceFile, Span
from sibon.tool.surface import formats
from sibon.tool.surface.blocks import LoopNode, body_after_docstring, bound_names, contract_block, is_spec_block, loop_block
from sibon.tool.types import table
from sibon.tool.types.check import TypedModule
from sibon.tool.types.exprs import is_none
from sibon.tool.types.helpers import helpers
from sibon.tool.types.symbols import Function, ParamInfo, defaults_of, field_defaults, int_literal, loop_counter
from sibon.tool.types.ty import (
    UNKNOWN, Cap, Choice, DictOf, Exc, Fn, MapView, Member, Record, SeqView, SetOf, TupleFix, Ty, element, is_value, runtime_class,
)

type Reading = Literal["ro", "move", "take"]

_OPERATORS: dict[type[ast.AST], str] = {
    ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "floordiv", ast.Mod: "mod", ast.Pow: "pow",
    ast.BitOr: "or", ast.BitAnd: "and", ast.BitXor: "xor", ast.LShift: "lshift", ast.RShift: "rshift",
    ast.Invert: "invert", ast.USub: "neg", ast.UAdd: "pos", ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt", ast.LtE: "le",
    ast.Gt: "gt", ast.GtE: "ge", ast.Is: "eq", ast.IsNot: "ne",
}
_SWAP_INDEX = (ast.Add, ast.Sub, ast.Mult)
# Builtin methods whose arguments become part of the receiver or of the result.
_TAKES_OWNERSHIP = frozenset({"list.append", "list.insert", "dict.pop"})


def lower_module(src: SourceFile, typed: TypedModule) -> dict[str, ir.FunctionBody]:
    known = helpers(typed)
    return {n: Lowerer(src, typed, known).function(fn) for n, fn in typed.module.everything.items() if fn.supported and not fn.lemma and not fn.trusted}


def conjunction(expr: ast.expr) -> list[ast.expr]:
    if isinstance(expr, ast.BoolOp) and isinstance(expr.op, ast.And):
        return [part for value in expr.values for part in conjunction(value)]
    return [expr]


def is_mutable(ty: Ty) -> bool:
    """Whether a value of this type is tracked by the ownership rules."""
    return not is_value(ty) and not isinstance(ty, (Fn, Exc))


class Lowerer:
    def __init__(self, src: SourceFile, typed: TypedModule, known: Collection[str]) -> None:
        self.src = src
        self.module = typed.module
        self.types = typed.expr_types
        self.captures = typed.capture_types
        self.helpers = known                # what fails in one of them can be an exception that its caller declares or handles
        self.out: list[ir.Statement] = []
        self.asserts = False                # a failing operation is an obligation here
        self.counter = 0
        self.names: dict[str, str] = {}     # local names, and what they are called in BIR

    def function(self, fn: Function) -> ir.FunctionBody:
        body = body_after_docstring(fn.node.body)
        if contract_block(fn.node) is not None:
            body = body[1:]
        self.names = {n: n for n in (*(p.name for p in fn.params), *bound_names(body))}
        params = tuple(ir.Param(p.name, p.mode, is_mutable(p.ty)) for p in fn.params)
        return follow(ir.FunctionBody(fn.name, params, self.block(body)))

    def formula(self, expr: ast.expr, names: Mapping[str, str]) -> ir.Formula:
        """A specification expression, in which every failure is an obligation."""
        self.names = dict(names)
        with self.obligations(), self.collecting() as out:
            arg = self.value(expr)
        return ir.Formula(tuple(out), arg, self.src.segment(expr), self.span(expr), names, tuple(conjunction(expr)))

    def proof(self, stmt: ir.Ghost) -> ir.Block:
        """The statements of a proof block."""
        self.names = dict(stmt.names)
        with self.obligations():
            return self.block(stmt.statements)

    # --- helpers --------------------------------------------------------------------------------------

    def span(self, node: ast.AST) -> Span:
        return self.src.span(node)

    def temp(self) -> str:
        self.counter += 1
        return f"%{self.counter}"

    @contextmanager
    def collecting(self) -> Generator[list[ir.Statement]]:
        saved, self.out = self.out, []
        try:
            yield self.out
        finally:
            self.out = saved

    @contextmanager
    def obligations(self) -> Generator[None]:
        saved, self.asserts = self.asserts, True
        try:
            yield
        finally:
            self.asserts = saved

    @contextmanager
    def bound(self, names: Iterable[str]) -> Generator[None]:
        """Names of a lambda or a comprehension. They get fresh names if they hide a local variable."""
        saved = self.names
        renamed: dict[str, str] = {}
        for name in names:
            if name in saved:
                self.counter += 1
                renamed[name] = f"{name}%{self.counter}"
            else:
                renamed[name] = name
        self.names = saved | renamed
        try:
            yield
        finally:
            self.names = saved

    def bind(self, value: ir.Value, node: ast.AST) -> str:
        name = self.temp()
        ty = self.type_of(node) if isinstance(node, ast.expr) else UNKNOWN
        self.out.append(ir.Let(name, value, self.span(node), ty))
        return name

    def type_of(self, expr: ast.expr) -> Ty:
        return self.types.get(expr, UNKNOWN)

    def enum_member(self, expr: ast.expr) -> Member | None:
        if isinstance(expr, ast.Attribute) and isinstance(expr.value, ast.Name) and expr.value.id not in self.names \
                and expr.value.id in self.module.enums:
            return self.module.enums[expr.value.id].members[expr.attr]
        return None

    def mutable(self, expr: ast.expr) -> bool:
        match expr:
            case ast.Constant():
                return False
            case ast.Name(id=name) if name not in self.names:
                return False                                       # a constant of the module, also if it is a list
            case ast.List() | ast.ListComp() | ast.Dict() | ast.DictComp() | ast.Set() | ast.SetComp():
                return True
            case ast.Tuple(elts=elts) if expr not in self.types:
                return any(self.mutable(e) for e in elts)
            case _:
                return is_mutable(self.type_of(expr))

    def builtin(self, expr: ast.expr) -> str | None:
        """The builtin operation or specification word that a name in call position denotes."""
        if not isinstance(expr, ast.Name) or expr.id in self.names or expr.id in self.module.functions \
                or expr.id in self.module.records:
            return None
        return self.module.vocabulary.get(expr.id, expr.id)

    # --- operands -------------------------------------------------------------------------------------

    def value(self, expr: ast.expr, reading: Reading = "ro") -> ir.Arg:
        """Evaluate an expression to an operand. `reading` says what happens to a mutable value."""
        if isinstance(expr, ast.Constant):
            assert expr.value is None or isinstance(expr.value, (int, str))
            return ir.Const(expr.value)
        if self.mutable(expr):
            return self.reference(expr, reading)
        member = self.enum_member(expr)
        if member is not None:
            return ir.Const(member)
        match expr:
            case ast.NamedExpr():
                return self.value(self.named(expr), reading)
            case ast.Name(id=name):
                if name in self.names:
                    return ir.Use(ir.Place(self.names[name]), "copy", self.span(expr), self.type_of(expr))
                return ir.Global(name)
            case ast.Attribute():
                base = self.value(expr.value)
                place = base.place if isinstance(base, ir.Use) else ir.Place(self.bind(ir.Load(base), expr.value))
                return ir.Use(place.then(ir.Field(expr.attr)), "copy", self.span(expr), self.type_of(expr))
            case ast.Subscript() if (index := self.static_index(expr)) is not None:
                return ir.Use(self.place(expr.value).then(ir.Item(index)), "copy", self.span(expr), self.type_of(expr))
            case _:
                return ir.Use(ir.Place(self.bind(self.compute(expr), expr)), "copy", self.span(expr), self.type_of(expr))

    def reference(self, expr: ast.expr, reading: Reading) -> ir.Use:
        """An operand for a mutable value: a place of the program, or a temporary that holds a new value."""
        span, ty = self.span(expr), self.type_of(expr)
        match expr:
            case ast.NamedExpr():
                return self.reference(self.named(expr), reading)
            case ast.Name() | ast.Attribute() | ast.Subscript() if not _is_slice(expr):
                return ir.Use(self.place(expr), reading, span, ty)
            case ast.IfExp():
                name = self.temp()
                self.choose(name, expr, reading)
                return ir.Use(ir.Place(name), reading, span, ty)
            case _:
                return ir.Use(ir.Place(self.bind(self.compute(expr), expr)), "ro" if reading == "ro" else "move", span, ty)

    def named(self, expr: ast.NamedExpr) -> ast.Name:
        """Give the value of an expression a name. Only the type checker makes such expressions."""
        self.names = {**self.names, expr.target.id: expr.target.id}
        self.out.append(ir.Let(expr.target.id, self.assigned(expr.value, "take"), self.span(expr), self.type_of(expr)))
        return expr.target

    def choose(self, name: str, expr: ast.IfExp, reading: Reading) -> None:
        condition = self.value(expr.test)
        branches: list[ir.Block] = []
        for branch in (expr.body, expr.orelse):
            with self.collecting() as out:
                out.append(ir.Let(name, self.assigned(branch, reading), self.span(branch), self.type_of(branch)))
            branches.append(tuple(out))
        self.out.append(ir.If(condition, branches[0], branches[1], self.span(expr)))

    def assigned(self, expr: ast.expr, reading: Reading) -> ir.Value:
        """The right side of an assignment. A new value needs no temporary."""
        if self.mutable(expr):
            simple = isinstance(expr, (ast.Name, ast.Attribute, ast.IfExp)) or (isinstance(expr, ast.Subscript) and not _is_slice(expr))
        else:
            simple = isinstance(expr, (ast.Constant, ast.Name, ast.Attribute, ast.IfExp, ast.BoolOp, ast.Compare)) \
                or self.static_index(expr) is not None
        return ir.Load(self.value(expr, reading)) if simple else self.compute(expr)

    def static_index(self, expr: ast.expr) -> int | None:
        """The position that a literal index selects from a fixed tuple."""
        if not isinstance(expr, ast.Subscript):
            return None
        base = self.type_of(expr.value)
        index = int_literal(expr.slice)
        return index % len(base.items) if isinstance(base, TupleFix) and index is not None else None

    def place(self, expr: ast.expr) -> ir.Place:
        """The place of an expression that names one, after a check that it exists; otherwise a temporary."""
        if isinstance(expr, ast.Name) and expr.id in self.names:
            return ir.Place(self.names[expr.id])
        if isinstance(expr, ast.Attribute) and self.enum_member(expr) is None:
            return self.place(expr.value).then(ir.Field(expr.attr))
        if isinstance(expr, ast.Subscript) and self.mutable(expr) and not _is_slice(expr):
            static = self.static_index(expr)
            if static is not None:
                return self.place(expr.value).then(ir.Item(static))
            place = self.element_place(expr)
            self.out.append(ir.Probe(place, self.asserts, self.span(expr)))
            return place
        arg = self.value(expr)
        return arg.place if isinstance(arg, ir.Use) else ir.Place(self.bind(ir.Load(arg), expr))

    def element_place(self, expr: ast.Subscript) -> ir.Place:
        base = self.place(expr.value)
        index = self.value(expr.slice)
        if isinstance(index, ir.Use) and index.place.path:      # the object can change before the place is used
            index = ir.Use(ir.Place(self.bind(ir.Load(index), expr.slice)), "copy", index.span, index.ty)
        assert isinstance(index, (ir.Const, ir.Use, ir.Global))
        return base.then(ir.At(index))

    # --- operations -----------------------------------------------------------------------------------

    def operation(self, name: str, *args: ir.Arg, names: tuple[str, ...] = ()) -> ir.Op:
        return ir.Op(name, args, names, self.asserts)

    def compute(self, expr: ast.expr) -> ir.Value:
        match expr:
            case ast.BinOp():
                left = self.value(expr.left)
                return self.operation(_OPERATORS[type(expr.op)], left, self.value(expr.right))
            case ast.UnaryOp(op=ast.Not()):
                return self.operation("not", self.value(expr.operand))
            case ast.UnaryOp():
                return self.operation(_OPERATORS[type(expr.op)], self.value(expr.operand))
            case ast.BoolOp():
                return self.connective(expr)
            case ast.Compare():
                return self.comparison(expr)
            case ast.IfExp():
                name = self.temp()
                self.choose(name, expr, "ro")
                return ir.Load(ir.Use(ir.Place(name)))
            case ast.Subscript():
                return self.subscript(expr)
            case ast.JoinedStr():
                parts = [self.value(p) if isinstance(p, ast.Constant) else
                         ir.Use(ir.Place(self.bind(self.operation("format", self.value(p.value), ir.Const(formats.literal(p))), p.value)))
                         for p in expr.values if isinstance(p, (ast.Constant, ast.FormattedValue))]
                return self.operation("concat", *parts)
            case ast.Tuple(elts=elts):
                return ir.Build("tuple", tuple(self.value(e, "move") for e in elts))
            case ast.List(elts=elts):
                return ir.Build("list", tuple(self.value(e, "move") for e in elts))
            case ast.Dict():
                pairs = [(k, v) for k, v in zip(expr.keys, expr.values, strict=True) if k is not None]
                return ir.Build("dict", tuple(self.value(e, "move") for pair in pairs for e in pair))
            case ast.Set(elts=elts):
                return ir.Build("set", tuple(self.value(e) for e in elts))
            case ast.ListComp():
                return self.comprehension("list", expr.generators, (expr.elt,))
            case ast.SetComp():
                return self.operation("set", self.iterable(ast.copy_location(ast.GeneratorExp(expr.elt, expr.generators), expr)))
            case ast.DictComp(value=ast.expr() as value):
                return self.comprehension("dict", expr.generators, (expr.key, value))
            case ast.Call():
                return self.call(expr)
            case ast.Await(value=ast.Call() as child):
                return self.coroutine(child, self.asserts)
            case ast.Attribute() | ast.Name() | ast.Constant():
                return ir.Load(self.value(expr))
            case _:
                raise AssertionError(f"not an expression of the subset: {ast.dump(expr)}")

    def connective(self, expr: ast.BoolOp) -> ir.Value:
        name = self.temp()
        self.short_circuit(name, expr.values, isinstance(expr.op, ast.And))
        return ir.Load(ir.Use(ir.Place(name)))

    def short_circuit(self, name: str, values: Sequence[ast.expr], conjunction: bool) -> None:
        first, *rest = values
        self.out.append(ir.Let(name, self.assigned(first, "ro"), self.span(first)))
        if rest:
            with self.collecting() as out:
                self.short_circuit(name, rest, conjunction)
            more, skip = tuple(out), ()
            self.out.append(ir.If(ir.Use(ir.Place(name)), more if conjunction else skip,
                                  skip if conjunction else more, self.span(first)))

    def comparison(self, expr: ast.Compare) -> ir.Value:
        if len(expr.ops) == 1 and isinstance(expr.ops[0], (ast.Is, ast.IsNot)) and (is_none(expr.left) or is_none(expr.comparators[0])):
            left, right = expr.left, expr.comparators[0]
            test = self.operation("isinstance", self.value(right if is_none(left) else left), names=("None",))
            if isinstance(expr.ops[0], ast.Is):
                return test
            return self.operation("not", ir.Use(ir.Place(self.bind(test, expr))))
        name = self.temp()
        self.chain(name, expr, self.value(expr.left), 0)
        return ir.Load(ir.Use(ir.Place(name)))

    def chain(self, name: str, expr: ast.Compare, left: ir.Arg, position: int) -> None:
        op, right = expr.ops[position], expr.comparators[position]
        span = self.span(expr)
        if isinstance(op, (ast.In, ast.NotIn)):
            if isinstance(right, (ast.Tuple, ast.List)):
                test = self.operation("among", left, *(self.value(e) for e in right.elts))
            else:
                test = self.operation("contains", left, self.iterable(right))
            if isinstance(op, ast.NotIn):
                test = self.operation("not", ir.Use(ir.Place(self.bind(test, expr))))
            self.out.append(ir.Let(name, test, span))
            return
        operand = self.value(right)
        self.out.append(ir.Let(name, self.operation(_OPERATORS[type(op)], left, operand), span))
        if position + 1 < len(expr.ops):
            with self.collecting() as out:
                self.chain(name, expr, operand, position + 1)
            self.out.append(ir.If(ir.Use(ir.Place(name)), tuple(out), (), span))

    def subscript(self, expr: ast.Subscript) -> ir.Value:
        base = self.value(expr.value)
        if isinstance(expr.slice, ast.Slice):
            if expr.slice.step is not None:
                return self.operation("reverse_slice", base)
            bounds = [ir.Const(None) if b is None else self.value(b) for b in (expr.slice.lower, expr.slice.upper)]
            return self.operation("slice", base, *bounds)
        return self.operation("index", base, self.value(expr.slice))

    # --- iteration --------------------------------------------------------------------------------------

    def comprehension(self, kind: Literal["list", "dict"], generators: Sequence[ast.comprehension],
                      parts: Sequence[ast.expr]) -> ir.Comprehension:
        return self.generated(kind, generators, lambda: tuple(self.value(p, "move") for p in parts))

    def generated(self, kind: Literal["list", "dict"], generators: Sequence[ast.comprehension],
                  make: Callable[[], tuple[ir.Arg, ...]]) -> ir.Comprehension:
        clauses: list[ir.Clause] = []

        def nest(remaining: Sequence[ast.comprehension], source: ir.Iterator | None) -> tuple[ir.Block, tuple[ir.Arg, ...]]:
            if not remaining:
                with self.collecting() as out:
                    values = make()
                return tuple(out), values
            first, *rest = remaining
            with self.collecting() as before:
                source = source or self.iterator(first.iter)
            with self.bound(_target_names(first.target)):
                target = self.target(first.target)
                conditions: list[tuple[ir.Block, ir.Arg]] = []
                for test in first.ifs:
                    with self.collecting() as out:
                        condition = self.value(test)
                    conditions.append((tuple(out), condition))
                clauses.append(ir.Clause(tuple(before), target, source, tuple(conditions)))
                return nest(rest, None)

        # The first iterable is evaluated outside the comprehension.
        outer = self.iterator(generators[0].iter)
        with self.obligations():
            body, values = nest(generators, outer)
        return ir.Comprehension(kind, tuple(clauses), body, values)

    def target(self, target: ast.expr) -> ir.Target:
        if isinstance(target, ast.Tuple):
            return tuple(self.target(t) for t in target.elts)
        assert isinstance(target, ast.Name)
        if target.id == "_":
            return None
        return ir.Bind(self.names[target.id], self.mutable(target), self.span(target))

    def iterable(self, expr: ast.expr) -> ir.Arg:
        """An argument that the operation iterates over."""
        if isinstance(expr, ast.GeneratorExp):
            values = self.comprehension("list", expr.generators, (expr.elt,))
            return ir.Use(ir.Place(self.bind(values, expr)), "move", self.span(expr))
        if self.iterator_call(expr) is not None:
            return ir.Iterate(self.iterator(expr))
        return self.value(expr)

    def iterator_call(self, expr: ast.expr) -> str | None:
        if not isinstance(expr, ast.Call):
            return None
        name = self.builtin(expr.func)
        if name in table.ITERATOR_FUNCTIONS:
            return name
        if isinstance(expr.func, ast.Attribute) and expr.func.attr in table.ITERATOR_METHODS \
                and isinstance(self.type_of(expr.func.value), (DictOf, MapView)):
            return expr.func.attr
        return None

    def iterator(self, expr: ast.expr) -> ir.Iterator:
        name = self.iterator_call(expr)
        if name is None:
            return ir.Elements(self.value(expr), "keys" if isinstance(self.type_of(expr), (DictOf, MapView)) else "elements")
        assert isinstance(expr, ast.Call)
        if name in ("keys", "values", "items"):
            assert isinstance(expr.func, ast.Attribute)
            what: Literal["keys", "values", "items"] = "keys" if name == "keys" else "values" if name == "values" else "items"
            return ir.Elements(self.value(expr.func.value), what)
        if name == "range":
            made = ir.Range(tuple(self.value(a) for a in expr.args))
            if len(made.args) == 3:                             # an error comes before the next argument is evaluated
                self.out.append(ir.Let(None, self.operation("range step", made.args[2]), self.span(expr)))
            return made
        if name == "zip":
            return ir.Zip(tuple(self.iterator(a) for a in expr.args))
        source = self.iterator(expr.args[0])
        if name == "reversed":
            return ir.Reversed(source)
        start = [*expr.args[1:], *(kw.value for kw in expr.keywords)]
        return ir.Enumerate(source, self.value(start[0]) if start else ir.Const(0))

    # --- calls ------------------------------------------------------------------------------------------

    def call(self, expr: ast.Call) -> ir.Value:
        func = expr.func
        if isinstance(func, ast.Attribute):
            return self.method_call(expr, func)
        called = func.value if isinstance(func, ast.Subscript) else func    # `Stack[int](...)`
        assert isinstance(called, ast.Name)
        name = called.id
        if name in self.names:
            return ir.CallValue(self.names[name], tuple(self.value(a) for a in expr.args))
        if name in self.module.functions:
            fn = self.module.functions[name]
            return ir.Call(name, self.arguments(expr, fn.params, defaults_of(fn)), self.asserts or not fn.raises)
        if name in self.module.records:
            made = self.type_of(expr)
            assert isinstance(made, Record)
            return self.construct(expr, made.name)
        if name in self.module.newtypes:
            return self.compute(expr.args[0])
        return self.builtin_call(expr, self.module.vocabulary.get(name, name))

    def arguments(self, expr: ast.Call, params: Sequence[ParamInfo], defaults: dict[str, ast.expr]) -> tuple[ir.Arg, ...]:
        """One operand per parameter. The expressions are evaluated in the order in which they are written."""
        positional = [p for p in params if not p.keyword_only]
        by_name = {p.name: p for p in params}
        given = [*zip(positional, expr.args), *((by_name[kw.arg], kw.value) for kw in expr.keywords if kw.arg is not None)]
        values = {p.name: self.argument(arg, p) for p, arg in given}
        return tuple(values[p.name] if p.name in values else self.default(defaults[p.name]) for p in params)

    def default(self, expr: ast.expr) -> ir.Arg:
        """A default is a constant expression of the module; the caller's names mean nothing in it."""
        saved, self.names = self.names, {}
        try:
            return self.value(expr, "move")
        finally:
            self.names = saved

    def argument(self, arg: ast.expr, param: ParamInfo) -> ir.Arg:
        if isinstance(param.ty, Fn):
            return self.function_value(arg)
        if param.mode == "mut":
            return ir.Use(self.place(arg), "mut", self.span(arg))
        return self.value(arg, "move" if param.mode == "own" else "ro")

    def construct(self, expr: ast.Call, name: str) -> ir.Value:
        info = self.module.records[name]
        return ir.Build(name, self.arguments(expr, info.fields, field_defaults(info.node)))

    def function_value(self, expr: ast.expr) -> ir.Arg:
        match expr:
            case ast.Lambda(args=args, body=body):
                params = [a.arg for a in args.posonlyargs + args.args]
                free = {n.id for n in ast.walk(body) if isinstance(n, ast.Name)} - set(params)
                captures = tuple(sorted({self.names[n] for n in free if n in self.names}))
                with self.bound(params), self.obligations(), self.collecting() as out:
                    result = self.value(body, "move")
                    names = tuple(self.names[p] for p in params)
                return ir.Closure(names, captures, tuple(out), result)
            case ast.Name(id=name) if name not in self.names:
                return ir.FunctionRef(name)
            case ast.Attribute():
                return ir.BoundMethod(self.value(expr.value), self.method_name(expr))
            case _:
                return self.value(expr)

    # --- coroutines ---------------------------------------------------------------------------------------

    def coroutine(self, expr: ast.Call, asserts: bool) -> ir.Call | ir.Each | ir.Gather:
        """A coroutine that runs at once. Its arguments cannot fail if other children of a `gather` could be left behind."""
        word = self.builtin(expr.func)
        if word == "gather":
            with self.obligations():
                return ir.Gather(tuple(ir.Child(self.coroutine(c, asserts), self.span(c)) for c in expr.args if isinstance(c, ast.Call)))
        if word == "gather_all":
            return self.each(expr, asserts)
        made = self.compute(expr)
        assert isinstance(made, ir.Call)
        return replace(made, asserts=asserts or not self.module.everything[made.function].raises)

    def each(self, expr: ast.Call, asserts: bool) -> ir.Each:
        source = expr.args[0]
        assert isinstance(source, ast.GeneratorExp) and isinstance(source.elt, ast.Call)
        for kw in expr.keywords:
            limit = ir.Op("limit", (self.value(kw.value),), asserts=True)
            self.out.append(ir.Let(None, limit, self.span(expr)))
        call, receiver = source.elt, None
        if isinstance(call.func, ast.Attribute) and call.func.value in self.types:
            name, receiver = self.method_name(call.func), call.func.value
        elif isinstance(call.func, ast.Attribute):
            name = ast.unparse(call.func)                       # a static method
        else:
            assert isinstance(call.func, ast.Name)
            name = call.func.id
        fn = self.module.everything[name]
        params = fn.params if receiver is None else fn.params[1:]
        given = [] if receiver is None else [(fn.params[0], receiver)]
        given += [*zip((p for p in params if not p.keyword_only), call.args)]
        given += [(next(p for p in params if p.name == kw.arg), kw.value) for kw in call.keywords]
        targets = {n for g in source.generators for n in _target_names(g.target)}
        args: dict[str, ir.Arg | int] = {}
        varying: list[tuple[ParamInfo, ast.expr]] = []
        with self.obligations():
            for param, arg in given:
                if isinstance(param.ty, (Fn, Cap)) or isinstance(arg, ast.Constant) or isinstance(arg, ast.Name) and arg.id not in targets:
                    args[param.name] = self.argument(arg, param)
                else:
                    args[param.name] = len(varying)
                    varying.append((param, arg))
        elements = self.generated("list", source.generators, lambda: (self.element([a for _, a in varying], call),))
        first = source.generators[0].iter                       # evaluated outside, where a target still means another variable
        outside = {*ast.walk(first)}
        used = {n.id for n in ast.walk(source) if isinstance(n, ast.Name) and n.id in self.names and self.mutable(n)
                and (n in outside or n.id not in targets)}
        shared = used if any(is_mutable(p.ty) for p, _ in varying) else set[str]()
        reads = tuple(ir.Use(ir.Place(self.names[n]), "ro", self.span(source)) for n in sorted(shared))
        defaults = defaults_of(fn)
        return ir.Each(name, elements, tuple(args[p.name] if p.name in args else self.default(defaults[p.name]) for p in fn.params),
                       reads, asserts or not fn.raises)

    def element(self, varying: Sequence[ast.expr], call: ast.Call) -> ir.Arg:
        if len(varying) == 1:
            return self.value(varying[0])
        name = self.temp()
        made = ir.Build("tuple", tuple(self.value(a) for a in varying) or (ir.Const(0), ir.Const(0)))
        self.out.append(ir.Let(name, made, self.span(call)))
        return ir.Use(ir.Place(name), "ro" if any(self.mutable(a) for a in varying) else "copy", self.span(call))

    def method_name(self, func: ast.Attribute) -> str:
        ty = self.type_of(func.value)
        match ty:
            case Record(name) | Choice(name) | Cap(name):
                return f"{name}.{func.attr}"
            case SeqView():
                return f"tuple.{func.attr}"
            case MapView():
                return f"dict.{func.attr}"
            case SetOf():
                return f"set.{func.attr}"
            case _:
                return f"{runtime_class(ty)}.{func.attr}"

    def method_call(self, expr: ast.Call, func: ast.Attribute) -> ir.Value:
        if func.value not in self.types and isinstance(func.value, ast.Name):
            fn = self.module.everything[f"{func.value.id}.{func.attr}"]             # a static method
            return ir.Call(fn.name, tuple(self.arguments(expr, fn.params, defaults_of(fn))), self.asserts or not fn.raises)
        base = self.type_of(func.value)
        name = self.method_name(func)
        if isinstance(base, (Record, Choice, Cap)):
            fn = self.module.everything[name]
            receiver = self.argument(func.value, fn.params[0])
            return ir.Call(name, (receiver, *self.arguments(expr, fn.params[1:], defaults_of(fn))),
                           self.asserts or not fn.raises and name not in self.helpers)
        method = table.methods(base)[func.attr]
        receiver = ir.Use(self.place(func.value), "mut", self.span(func.value)) if method.procedure \
            else self.value(func.value)
        positional = [p for p in method.params if p.name is None]
        args = [self.iterable(a) if p.kind == "iterable" else
                self.value(a, "move" if name in _TAKES_OWNERSHIP else "ro")
                for p, a in zip(positional, expr.args)]
        return self.with_keywords(name, [receiver, *args], expr.keywords)

    def with_keywords(self, name: str, args: list[ir.Arg], keywords: list[ast.keyword]) -> ir.Op:
        names = tuple(kw.arg for kw in keywords if kw.arg is not None)
        args += [self.function_value(kw.value) if kw.arg == "key" else self.value(kw.value) for kw in keywords]
        return self.operation(name, *args, names=names)

    def implication(self, premise: ast.expr, conclusion: ast.expr) -> ir.Value:
        name = self.temp()
        self.out.append(ir.Let(name, ir.Load(ir.Const(True)), self.span(premise)))
        condition = self.value(premise)
        with self.collecting() as out:
            out.append(ir.Let(name, self.assigned(conclusion, "ro"), self.span(conclusion)))
        self.out.append(ir.If(condition, tuple(out), (), self.span(premise)))
        return ir.Load(ir.Use(ir.Place(name)))

    def everything(self, expr: ast.Call, name: str) -> ir.Value:
        """`forall(T, lambda x: P)` as `all(P for x in ...)` over the values of `T`."""
        claim = expr.args[1]
        assert isinstance(claim, ast.Lambda)
        x = (claim.args.posonlyargs + claim.args.args)[0].arg
        with self.obligations(), self.bound([x]):
            with self.collecting() as out:
                holds = self.value(claim.body)
            clause = ir.Clause((), ir.Bind(self.names[x], False, self.span(claim)), ir.Everything(self.type_of(expr.args[0])), ())
        values = self.bind(ir.Comprehension("list", (clause,), tuple(out), (holds,)), expr)
        return self.operation(name, ir.Use(ir.Place(values), "move", self.span(expr)))

    def builtin_call(self, expr: ast.Call, name: str) -> ir.Value:
        if name == "bisect":
            name = "bisect_right"
        if name == "deque":
            name = "list"
        if name == "implies":
            return self.implication(*expr.args)
        if name in ("forall", "exists"):
            return self.everything(expr, "all" if name == "forall" else "any")
        if name == "done":
            return ir.Load(ir.Use(ir.Place(_done(expr.args[0])), "ro"))
        if name == "calls":
            method = expr.args[0]
            assert isinstance(method, ast.Attribute) and isinstance(method.value, ast.Name)
            return ir.Load(ir.Use(ir.Place(ir.history(self.names[method.value.id], method.attr)), "ro"))
        if name == "old":
            with self.collecting() as out:
                arg = self.value(expr.args[0])
            return ir.Old(tuple(out), arg)
        if name == "isinstance":
            subject, classes = expr.args
            chosen = classes.elts if isinstance(classes, ast.Tuple) else [classes]
            return self.operation(name, self.value(subject), names=tuple(c.id for c in chosen if isinstance(c, ast.Name)))
        if name in ("list", "tuple", "dict", "set", "frozenset") and expr.args and isinstance(expr.args[0], ast.GeneratorExp):
            source = expr.args[0]
            if name == "list":
                return self.comprehension("list", source.generators, (source.elt,))
            return self.operation(name, self.iterable(source))
        if name in ("sum", "all", "any", "sorted", "list", "tuple", "dict", "set", "frozenset") \
                or (name in ("min", "max") and len(expr.args) == 1):
            args = [self.iterable(expr.args[0]), *(self.value(a) for a in expr.args[1:])] if expr.args else []
            return self.with_keywords(name, args, expr.keywords)
        return self.with_keywords(name, [self.value(a) for a in expr.args], expr.keywords)

    # --- statements -------------------------------------------------------------------------------------

    def block(self, stmts: Sequence[ast.stmt]) -> ir.Block:
        with self.collecting() as out:
            for stmt in stmts:
                self.statement(stmt)
        return tuple(out)

    def ghost(self, stmts: Sequence[ast.stmt], node: ast.AST) -> ir.Ghost:
        return ir.Ghost(tuple(stmts), tuple(sorted(self.names.items())), self.span(node))

    def loop_body(self, loop: LoopNode) -> tuple[ir.Ghost | None, ir.Block]:
        block = loop_block(loop)
        if block is None:
            return None, self.block(loop.body)
        return self.ghost(block.body, block), self.block(loop.body[1:])

    def statement(self, stmt: ast.stmt) -> None:
        span = self.span(stmt)
        match stmt:
            case ast.Expr(value=value):
                self.expression_statement(value, span)
            case ast.Assign():
                self.assign(stmt.targets[0], stmt.value, span)
            case ast.AnnAssign():
                if stmt.value is not None:
                    self.assign(stmt.target, stmt.value, span)
            case ast.AugAssign():
                self.augmented_assign(stmt, span)
            case ast.Return():
                self.out.append(ir.Return(ir.Const(None) if stmt.value is None else self.value(stmt.value, "move"), span))
            case ast.Raise():
                self.raise_statement(stmt, span)
            case ast.If():
                if is_spec_block(stmt):
                    self.out.append(self.ghost(stmt.body, stmt))
                elif isinstance(stmt.test, ast.Constant) and stmt.test.value is True and not stmt.orelse:
                    for inner in stmt.body:                                     # several statements that stand for one
                        self.statement(inner)
                else:
                    condition = self.value(stmt.test)
                    self.out.append(ir.If(condition, self.block(stmt.body), self.block(stmt.orelse), span))
            case ast.While():
                with self.collecting() as test:
                    condition = self.value(stmt.test)
                ghost, body = self.loop_body(stmt)
                self.out.append(ir.While(tuple(test), condition, ghost, body, span))
            case ast.For():
                source = self.iterator(stmt.iter)
                target = self.target(stmt.target)
                ghost, body = self.loop_body(stmt)
                self.out.append(ir.For(target, source, ghost, body, span, _done(stmt.iter), loop_counter(stmt)))
            case ast.Match():
                self.match_statement(stmt, span)
            case ast.Try():
                self.try_statement(stmt, span)
            case ast.Assert():
                self.out.append(ir.Assert(self.value(stmt.test), span))
            case ast.Break():
                self.out.append(ir.Break(span))
            case ast.Continue():
                self.out.append(ir.Continue(span))
            case ast.Pass():
                pass
            case _:
                raise AssertionError(f"not a statement of the subset: {type(stmt).__name__}")

    def expression_statement(self, expr: ast.expr, span: Span) -> None:
        if isinstance(expr, ast.Constant):
            return                                                              # a docstring
        if isinstance(expr, ast.Call) and self.builtin(expr.func) == "assert_never":
            self.out.append(ir.Unreachable(span))
        else:
            self.out.append(ir.Let(None, self.compute(expr), span, self.type_of(expr)))

    def raise_statement(self, stmt: ast.Raise, span: Span) -> None:
        if stmt.exc is None:
            self.out.append(ir.Raise(None, (), span))
            return
        call = stmt.exc if isinstance(stmt.exc, ast.Call) else None
        cls = call.func if call is not None else stmt.exc
        assert isinstance(cls, ast.Name)
        info = self.module.exceptions[cls.id]
        args: tuple[ir.Arg, ...] = ()
        if info.node is not None and info.fields:
            shape = call if call is not None else ast.Call(cls, [], [])
            args = self.arguments(shape, info.fields, field_defaults(info.node))
        elif call is not None:
            args = tuple(self.value(a) for a in call.args)
        self.out.append(ir.Raise(cls.id, args, span))

    def try_statement(self, stmt: ast.Try, span: Span) -> None:
        body = self.block(stmt.body)
        handlers: list[ir.Handler] = []
        for handler in stmt.handlers:
            classes = handler.type.elts if isinstance(handler.type, ast.Tuple) else [handler.type]
            caught = tuple(e for c in classes if isinstance(c, ast.Name) for e in self.module.raised_as(c.id))
            handlers.append(ir.Handler(caught, handler.name, self.block(handler.body)))
        orelse = self.block(stmt.orelse)
        with self.obligations():
            final = self.block(stmt.finalbody)
        self.out.append(ir.Try(body, tuple(handlers), orelse, final, span))

    # --- assignment -------------------------------------------------------------------------------------

    def assign(self, target: ast.expr, value: ast.expr, span: Span) -> None:
        if isinstance(target, ast.Name):
            if target.id == "_":
                self.out.append(ir.Let(None, self.assigned(value, "ro"), span, self.type_of(value)))
            else:
                self.out.append(ir.Let(self.names[target.id], self.assigned(value, "take"), span, self.type_of(value)))
        elif isinstance(target, (ast.Subscript, ast.Attribute)):
            self.store(target, self.value(value, "move"), span)
        else:
            assert isinstance(target, ast.Tuple)
            self.assign_tuple(target, value, span)

    def store(self, target: ast.Subscript | ast.Attribute, arg: ir.Arg, span: Span) -> None:
        place = self.place(target) if isinstance(target, ast.Attribute) else self.element_place(target)
        self.out.append(ir.Store(place, arg, self.asserts, span))

    def assign_tuple(self, target: ast.Tuple, value: ast.expr, span: Span) -> None:
        if not isinstance(value, ast.Tuple) or len(value.elts) != len(target.elts) \
                or any(isinstance(t, ast.Tuple) for t in target.elts):
            if isinstance(self.type_of(value), TupleFix):
                self.unpack(target, self.value(value, "take"), span)
            else:
                parts = self.operation("unpack", self.value(value), ir.Const(len(target.elts)))
                name = self.temp()
                self.out.append(ir.Let(name, parts, self.span(target)))         # where Python fails
                self.unpack(target, ir.Use(ir.Place(name), "copy", self.span(value)), span)
            return
        swapped = self.swap(target.elts, value.elts)
        if swapped is not None:
            self.out.append(ir.Swap(*swapped, span))
            return
        # Every right side is evaluated before the first target, and each target's index just before its store.
        values: list[ir.Arg] = []
        for part, source in zip(target.elts, value.elts, strict=True):
            name = self.bind(self.assigned(source, "take" if isinstance(part, ast.Name) else "move"), source)
            values.append(ir.Use(ir.Place(name), "take" if self.mutable(source) else "copy", self.span(source)))
        for part, arg in zip(target.elts, values, strict=True):
            self.assign_part(part, arg, span)

    def assign_part(self, target: ast.expr, arg: ir.Arg, span: Span) -> None:
        if isinstance(target, (ast.Subscript, ast.Attribute)):
            if isinstance(arg, ir.Use) and arg.mode == "take":
                arg = ir.Use(arg.place, "move", arg.span)
            with self.obligations():
                self.store(target, arg, span)
        else:
            assert isinstance(target, ast.Name)
            if target.id != "_":
                self.out.append(ir.Let(self.names[target.id], ir.Load(arg), span))

    def unpack(self, target: ast.Tuple, arg: ir.Arg, span: Span) -> None:
        """Unpack one tuple. With other targets than names, the parts go to temporaries and are stored from left to right."""
        direct = not any(isinstance(n, (ast.Subscript, ast.Attribute)) for n in ast.walk(target))
        parts: list[tuple[ast.expr, ir.Use]] = []

        def convert(part: ast.expr) -> ir.Target:
            if isinstance(part, ast.Tuple):
                return tuple(convert(p) for p in part.elts)
            if isinstance(part, ast.Name) and part.id == "_":
                return None
            mutable = self.mutable_element(part) if isinstance(part, ast.Subscript) else self.mutable(part)
            if direct:
                assert isinstance(part, ast.Name)
                return ir.Bind(self.names[part.id], mutable, self.span(part))
            name = self.temp()
            parts.append((part, ir.Use(ir.Place(name), "take" if mutable else "copy", self.span(part))))
            return ir.Bind(name, mutable, self.span(part))

        targets = tuple(convert(p) for p in target.elts)
        self.out.append(ir.Unpack(targets, arg, span))
        for part, use in parts:
            self.assign_part(part, use, span)

    def mutable_element(self, target: ast.Subscript) -> bool:
        base = self.type_of(target.value)
        return is_mutable(base.value if isinstance(base, DictOf) else element(base) or UNKNOWN)

    def swap(self, targets: Sequence[ast.expr], values: Sequence[ast.expr]) -> tuple[ir.Place, ir.Place] | None:
        """`xs[i], xs[j] = xs[j], xs[i]` for mutable elements, and `x.a, x.b = x.b, x.a` for mutable fields."""
        if len(targets) != 2:
            return None
        first, second = targets
        if isinstance(first, ast.Attribute) and isinstance(second, ast.Attribute) and self.mutable(first) and self.mutable(second) \
                and ast.dump(first.value) == ast.dump(second.value) and [_shape(v) for v in values] == [_shape(second), _shape(first)] \
                and _is_stable_place(first):
            return self.place(first), self.place(second)
        if not isinstance(first, ast.Subscript) or not isinstance(second, ast.Subscript) \
                or not self.mutable_element(first) or ast.dump(first.value) != ast.dump(second.value) \
                or [_shape(v) for v in values] != [_shape(second), _shape(first)] \
                or not (_is_stable_place(first) and _is_stable_place(second)):
            return None
        places: list[ir.Place] = []
        for node in values:                                     # CPython evaluates the right side first
            assert isinstance(node, ast.Subscript)
            places.append(self.element_place(node))
            self.out.append(ir.Probe(places[-1], self.asserts, self.span(node)))
        return places[1], places[0]

    def augmented_assign(self, stmt: ast.AugAssign, span: Span) -> None:
        target = stmt.target
        name = _OPERATORS[type(stmt.op)]
        if isinstance(target, ast.Name) and not self.mutable(target):
            current = ir.Use(ir.Place(self.names[target.id]), "copy", self.span(target))
            self.out.append(ir.Let(self.names[target.id], self.operation(name, current, self.value(stmt.value)), span))
        elif isinstance(target, ast.Subscript) and not self.mutable_element(target):
            place = self.element_place(target)
            projection = place.path[-1]
            assert isinstance(projection, ir.At) and projection.index is not None
            container = ir.Place(place.root, place.path[:-1])
            old = self.bind(self.operation("index", ir.Use(container, "ro", self.span(target.value)), projection.index), target)
            new = self.bind(self.operation(name, ir.Use(ir.Place(old)), self.value(stmt.value)), stmt)
            self.out.append(ir.Store(place, ir.Use(ir.Place(new)), self.asserts, span))
        elif isinstance(target, ast.Attribute) and not self.mutable(target):
            place = self.place(target)
            old = self.bind(ir.Load(ir.Use(place, "copy", self.span(target), self.type_of(target))), target)
            new = self.bind(self.operation(name, ir.Use(ir.Place(old)), self.value(stmt.value)), stmt)
            self.out.append(ir.Store(place, ir.Use(ir.Place(new)), self.asserts, span))
        else:
            if isinstance(target, ast.Subscript):
                place = self.element_place(target)
                self.out.append(ir.Probe(place, self.asserts, self.span(target)))
            else:
                place = self.place(target)
            self.out.append(ir.Let(None, self.operation(f"i{name}", ir.Use(place, "mut", self.span(target)),
                                                        self.value(stmt.value)), span))

    # --- match ------------------------------------------------------------------------------------------

    def match_statement(self, stmt: ast.Match, span: Span) -> None:
        subject = self.value(stmt.subject)
        cases: list[ir.Case] = []
        for case in stmt.cases:
            pattern = self.pattern(case.pattern)
            with self.collecting() as test:
                guard = None if case.guard is None else self.value(case.guard)
            cases.append(ir.Case(pattern, tuple(test), guard, self.block(case.body)))
        self.out.append(ir.Match(subject, tuple(cases), span))

    def pattern(self, node: ast.pattern) -> ir.Pattern:
        match node:
            case ast.MatchAs(pattern=inner, name=name):
                rest = ir.AnyPattern() if inner is None else self.pattern(inner)
                if name is None:
                    return rest
                target = ir.Bind(self.names[name], is_mutable(self.captures[node]), self.span(node))
                return ir.BindPattern(target, rest)
            case ast.MatchOr(patterns=options):
                return ir.OrPattern(tuple(self.pattern(p) for p in options))
            case ast.MatchSingleton(value=value):
                assert value is None or isinstance(value, bool)
                return ir.LiteralPattern(value)
            case ast.MatchValue(value=value):
                literal = self.enum_member(value) or int_literal(value)
                if literal is None:
                    assert isinstance(value, ast.Constant) and isinstance(value.value, str)
                    return ir.LiteralPattern(value.value)
                return ir.LiteralPattern(literal)
            case ast.MatchSequence(patterns=parts):
                return ir.TuplePattern(tuple(self.pattern(p) for p in parts))
            case ast.MatchClass(cls=ast.Name(id=name)):
                if name not in self.module.records:
                    whole = self.pattern(node.patterns[0]) if node.patterns else ir.AnyPattern()
                    return ir.ClassPattern(name, (), whole)
                given = [*zip((f.name for f in self.module.records[name].fields), node.patterns),
                         *zip(node.kwd_attrs, node.kwd_patterns, strict=True)]
                return ir.ClassPattern(name, tuple((f, self.pattern(p)) for f, p in given), ir.AnyPattern())
            case _:
                raise AssertionError(f"not a pattern of the subset: {ast.dump(node)}")


def _done(source: ast.expr) -> str:
    return f"done {ast.unparse(source)}"


def _is_slice(expr: ast.expr) -> bool:
    return isinstance(expr, ast.Subscript) and isinstance(expr.slice, ast.Slice)


def _shape(expr: ast.expr) -> str:
    """The text of a place, whether it is read or stored."""
    return ast.unparse(expr)


def _is_stable_place(expr: ast.expr) -> bool:
    """Whether evaluating the place again after a store gives the same place."""
    while isinstance(expr, (ast.Subscript, ast.Attribute)):
        if isinstance(expr, ast.Subscript) and not _is_stable_index(expr.slice):
            return False
        expr = expr.value
    return isinstance(expr, ast.Name)


def _is_stable_index(expr: ast.expr) -> bool:
    match expr:
        case ast.Constant() | ast.Name():
            return True
        case ast.UnaryOp(operand=operand):
            return _is_stable_index(operand)
        case ast.BinOp(left=left, op=op, right=right):
            return isinstance(op, _SWAP_INDEX) and _is_stable_index(left) and _is_stable_index(right)
        case _:
            return False


def _target_names(target: ast.expr) -> list[str]:
    return [n.id for n in ast.walk(target) if isinstance(n, ast.Name) and n.id != "_"]
