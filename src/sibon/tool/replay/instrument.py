"""Rewrite a module so that it reports to a monitor what happens while it runs."""
from __future__ import annotations

import ast
import copy
import typing
from collections.abc import Collection, Mapping, Sequence
from typing import Any

from sibon.tool.source import SourceFile, Span
from sibon.tool.surface.blocks import FunctionNode, Position, contract_block, is_spec_block, loop_block, position
from sibon.tool.types.symbols import loop_counter

FUNCTIONS = ast.FunctionDef, ast.AsyncFunctionDef
BEFORE, MEASURE, MARK, MONITOR, ITEM = "_sibon_before", "_sibon_measure", "_sibon_mark", "_sibon", "_sibon_item"
QUANTIFIER, ARGUMENTS = "_sibon_quantifier", "_sibon_arguments"


def functions(tree: ast.Module) -> dict[str, FunctionNode]:
    """The functions and methods of a module by their qualified names."""
    found: dict[str, FunctionNode] = {n.name: n for n in tree.body if isinstance(n, FUNCTIONS)}
    return found | {f"{c.name}.{n.name}": n for c in tree.body if isinstance(c, ast.ClassDef) for n in c.body if isinstance(n, FUNCTIONS)}


def parameters(node: FunctionNode) -> list[str]:
    return [a.arg for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs]


def decorated(node: FunctionNode, name: str) -> bool:
    return any(isinstance(d, ast.Name) and d.id == name for d in node.decorator_list)


def clauses(block: Sequence[ast.stmt], *names: str) -> list[ast.Call]:
    return [s.value for s in block if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
            and isinstance(s.value.func, ast.Name) and s.value.func.id in names]


def assigns_part(loop: ast.While | ast.For, name: str) -> bool:
    """Whether a loop assigns to a part of an object. A call can change it too, but here one cannot tell which calls do."""
    return any(isinstance(n, (ast.Attribute, ast.Subscript)) and isinstance(n.ctx, ast.Store) and _root(n) == name for n in ast.walk(loop))


def _root(expr: ast.expr) -> str:
    """The variable in front of `.field` and `[index]`."""
    while isinstance(expr, (ast.Attribute, ast.Subscript)):
        expr = expr.value
    return expr.id if isinstance(expr, ast.Name) else ""


def function(params: Sequence[str], body: ast.expr) -> ast.Lambda:
    return ast.Lambda(ast.arguments([], [ast.arg(p) for p in params], None, [], [], None, []), body)


def _method(receiver: str, name: str, *args: ast.expr) -> ast.Call:
    return ast.Call(ast.Attribute(ast.Name(receiver, ast.Load()), name, ast.Load()), list(args), [])


def _report(name: str, *args: ast.expr) -> ast.stmt:
    return ast.Expr(_method(MONITOR, name, *args))


def _tuple(items: Sequence[ast.expr]) -> ast.Tuple:
    return ast.Tuple(list(items), ast.Load())


class Formula(ast.NodeTransformer):
    """`implies`, `forall`, `exists`, `old`, `done` and `calls` as expressions of Python. `loops` maps what a loop iterates over to its record.

    `mark`: where the calls of this activation of the function start.
    """

    def __init__(self, params: Sequence[str], loops: Mapping[str, str], mark: ast.expr | None = None) -> None:
        self.params = params
        self.loops = loops
        self.mark = mark or ast.Constant(0)

    def of(self, expr: ast.expr) -> ast.expr:
        return typing.cast(ast.expr, self.visit(copy.deepcopy(expr)))

    def visit_Call(self, node: ast.Call) -> ast.expr:
        name = node.func.id.removeprefix("%") if isinstance(node.func, ast.Name) else ""
        if name == "done":
            return ast.copy_location(_method(self.loops[ast.unparse(node.args[0])], "done"), node)
        self.generic_visit(node)
        if name == "implies":
            return _implication(node)
        if name in ("forall", "exists"):
            return _quantifier(node, name)
        if name == "calls":
            return ast.copy_location(_method(MONITOR, "calls", node.func, node.args[0], self.mark), node)
        if name == "old":
            before = ast.Starred(ast.Name(BEFORE, ast.Load()), ast.Load())
            return ast.copy_location(ast.Call(function(self.params, node.args[0]), [before], []), node)
        return node


def _implication(node: ast.Call) -> ast.expr:
    """The consequent of `implies` is evaluated only if the antecedent holds, so it cannot be a call."""
    return ast.copy_location(ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), node.args[0]), node.args[1]]), node)


def _quantifier(node: ast.Call, name: str) -> ast.expr:
    return ast.copy_location(ast.Call(ast.Name(QUANTIFIER, ast.Load()), [ast.Constant(name == "forall"), *node.args], []), node)


_PLAIN = frozenset({"int", "str", "bool", "list", "dict", "set", "frozenset", "tuple"})


class _Reads(ast.NodeTransformer):
    """Specifications read `d[k]` without adding the key to a `defaultdict`, as `ITEM(d, k)`."""

    def __init__(self) -> None:
        self.inside = False

    def visit(self, node: ast.AST) -> ast.AST:
        before = self.inside
        if isinstance(node, FUNCTIONS):
            self.inside = any(decorated(node, d) for d in ("ghost", "invariant", "lemma"))
            node.body = [typing.cast(ast.stmt, self.visit(s)) for s in node.body]
        elif isinstance(node, ast.AnnAssign):
            node.value = typing.cast(ast.expr, self.visit(node.value)) if node.value is not None else None
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Subscript | ast.Name) and (isinstance(node.func, ast.Subscript) or node.func.id == "done"):
            node.args = node.args if isinstance(node.func, ast.Name) else [typing.cast(ast.expr, self.visit(a)) for a in node.args]
        else:
            self.inside = before or isinstance(node, ast.stmt) and is_spec_block(node)
            node = self.generic_visit(node)
            if self.inside and isinstance(node, ast.Subscript) and isinstance(node.ctx, ast.Load) and not isinstance(node.slice, ast.Slice):
                node = ast.copy_location(ast.Call(ast.Name(ITEM, ast.Load()), [node.value, node.slice], []), node)
        self.inside = before
        return node


def reading(tree: ast.Module) -> ast.Module:
    """The module with reads of a `defaultdict` as specifications mean them."""
    if any(isinstance(s, ast.ImportFrom) and s.module == "collections" for s in tree.body):
        _Reads().visit(tree)
    return tree


class _Passed(ast.NodeTransformer):
    """Functions that can fail are passed as lambdas, as in the proof, so that their calls belong to the function that passes them."""

    def __init__(self, passed: Collection[Position]) -> None:
        self.passed = passed

    def visit(self, node: ast.AST) -> ast.AST:
        self.generic_visit(node)
        if not isinstance(node, (ast.Name, ast.Attribute)) or position(node) not in self.passed:
            return node
        args = ast.arguments([], [], ast.arg(ARGUMENTS), [], [], None, [])
        call = ast.Call(node, [ast.Starred(ast.Name(ARGUMENTS, ast.Load()), ast.Load())], [])
        return ast.copy_location(ast.Lambda(args, ast.copy_location(call, node)), node)


def passing(tree: ast.Module, passed: Collection[Position]) -> ast.Module:
    if passed:
        _Passed(passed).visit(tree)
    return tree


class Instrument(ast.NodeTransformer):
    """Counts steps everywhere. In the watched function, specifications become checks; elsewhere they disappear.
    The body of a trusted function stays as it is, or the monitor answers for it if it must not run, as for a capability.

    `clauses` has the place and the text of every clause that the monitor is told about by number.
    """

    def __init__(self, src: SourceFile, watched: FunctionNode, run_trusted: bool) -> None:
        self.src = src
        self.run_trusted = run_trusted
        self.watched = watched
        self.inside = False
        self.params = parameters(watched)
        self.clauses: list[tuple[Span, str]] = []
        self.loops: dict[str, str] = {}
        self.annotations: dict[str, ast.expr] = {}              # of local variables, unless they name only builtin types
        self.count = 0
        self.objects = False                                    # whether the module has classes other than exceptions
        self.owner = self.params[0] if decorated(watched, "mutating") else None

    def visit_Module(self, node: ast.Module) -> ast.Module:
        self.objects = any(isinstance(n, ast.ClassDef) and not n.bases for n in node.body)
        self.generic_visit(node)
        return node

    def visit_ClassDef(self, node: ast.ClassDef) -> ast.stmt:
        declared = any(isinstance(b, ast.Name) and b.id == "Protocol" for b in node.bases)
        node.body = [self._function(n, f"{node.name}.{n.name}", declared) if isinstance(n, FUNCTIONS) else n for n in node.body]
        if node.decorator_list or not node.bases:               # it has fields
            hook = ast.arguments([], [ast.arg("self")], None, [], [], None, [])
            node.body.append(ast.FunctionDef("__post_init__", hook, [_report("built", ast.Name("self", ast.Load()))], [], type_params=[]))
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.stmt:
        return self._function(node, node.name)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.stmt:
        return self._function(node, node.name)

    def _function(self, node: FunctionNode, name: str, declared: bool = False) -> ast.stmt:
        contract = contract_block(node)
        self.inside = node is self.watched
        body = [s for s in node.body if s is not contract]
        given = ast.Constant(name), _tuple([ast.Name(p, ast.Load()) for p in parameters(node)])
        start = [_report("enter", *given)]
        if declared or decorated(node, "trusted"):
            node.body = [*start, *(body if self.run_trusted and not declared else [ast.Return(_method(MONITOR, "answer", *given))])]
            return node
        if self.inside:
            args = _tuple([ast.Name(p, ast.Load()) for p in self.params])
            measure = clauses(contract.body if contract is not None else [], "decreases")
            start.append(ast.Assign([ast.Name(BEFORE, ast.Store())], _method(MONITOR, "copy", args)))
            start.append(ast.Assign([ast.Name(MARK, ast.Store())], _method(MONITOR, "mark")))
            start.append(ast.Assign([ast.Name(MEASURE, ast.Store())], _method(MONITOR, "measured", self._measure(measure))))
        elif decorated(node, "lemma"):
            body = []                                           # a proof of its own
        node.body = start + self.block(body)
        return node

    def visit_Call(self, node: ast.Call) -> ast.expr:
        """`implies` and quantifiers in the body of a `@ghost` function. Everywhere else they are part of a clause."""
        self.generic_visit(node)
        name = node.func.id if isinstance(node.func, ast.Name) else ""
        return _implication(node) if name == "implies" else _quantifier(node, name) if name in ("forall", "exists") else node

    def visit_BinOp(self, node: ast.BinOp) -> ast.expr:
        self.generic_visit(node)
        node.right = self._exponent(node.op, node.right)
        return node

    def visit_AugAssign(self, node: ast.AugAssign) -> ast.stmt:
        self.generic_visit(node)
        node.value = self._exponent(node.op, node.value)
        return node

    def _exponent(self, op: ast.operator, value: ast.expr) -> ast.expr:
        if not isinstance(op, ast.Pow) or isinstance(value, ast.Constant):
            return value
        return ast.copy_location(_method(MONITOR, "exponent", value), value)

    def block(self, body: Sequence[ast.stmt]) -> list[ast.stmt]:
        found: list[ast.stmt] = []
        for stmt in body:
            touched = [*self._refined(stmt), *self._upheld(stmt)] if self.inside else []
            result: Any = self.visit(stmt)
            found += typing.cast(list[ast.stmt], result) if isinstance(result, list) else [result]
            found += [ast.copy_location(check, stmt) for check in touched]
        return found

    def _upheld(self, stmt: ast.stmt) -> list[ast.stmt]:
        """After a statement that can change an object: whether the objects in it still satisfy their invariants."""
        if not self.objects or not isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Expr)):
            return []
        nodes = [*ast.walk(stmt)]
        if not any(isinstance(n, ast.Call) or isinstance(n, (ast.Attribute, ast.Subscript)) and isinstance(n.ctx, ast.Store) for n in nodes):
            return []
        names = sorted({n.id for n in nodes if isinstance(n, ast.Name)})
        return [_report("upheld", self._clause(stmt), _tuple([ast.Constant(n) for n in names]), ast.Constant(self.owner))]

    def _refined(self, stmt: ast.stmt) -> list[ast.stmt]:
        """After a simple statement: whether the variables in it still conform to their annotations."""
        if not isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Expr)):
            return []
        if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            names = {n.id for n in ast.walk(stmt.annotation) if isinstance(n, ast.Name)}
            if not names <= _PLAIN:
                self.annotations[stmt.target.id] = stmt.annotation
            if stmt.value is None:
                return []
        checks: list[ast.stmt] = []
        for name in sorted({n.id for n in ast.walk(stmt) if isinstance(n, ast.Name)} & self.annotations.keys()):
            annotation = self.annotations[name]
            fits = function((), _method(MONITOR, "conforms", ast.Name(name, ast.Load()), copy.deepcopy(annotation)))
            checks.append(_report("check", ast.Constant("refinement"), self._clause(stmt, f"{name}: {ast.unparse(annotation)}"), fits))
        return checks

    # --- specifications ----------------------------------------------------------------------------------------

    @property
    def formula(self) -> Formula:
        return Formula(self.params, self.loops, ast.Name(MARK, ast.Load()))

    def _measure(self, found: Sequence[ast.Call]) -> ast.expr:
        parts = [self.formula.of(a) for c in found for a in c.args]
        return function((), _tuple(parts)) if parts else ast.Constant(None)

    def _clause(self, node: ast.expr | ast.stmt, text: str | None = None) -> ast.expr:
        self.clauses.append((self.src.span(node), self.src.segment(node) if text is None else text))
        return ast.Constant(len(self.clauses) - 1)

    def check(self, node: ast.Assert) -> ast.stmt:
        test = function((), self.formula.of(node.test))
        return ast.copy_location(_report("check", ast.Constant("assertion"), self._clause(node), test), node)

    def visit_If(self, node: ast.If) -> ast.stmt | list[ast.stmt]:
        if not is_spec_block(node):
            return self._parts(node)
        return self._proof(node.body, node) if self.inside else ast.copy_location(ast.Pass(), node)

    def _proof(self, body: Sequence[ast.stmt], at: ast.stmt) -> list[ast.stmt]:
        """A proof block. What goes wrong in it does not change what the program does."""
        kept = _Proof(self).block([s for s in body if not clauses([s], "invariant", "decreases", "assume")])
        if not kept:
            return []
        error = "_sibon_error"
        handler = ast.ExceptHandler(ast.Name("Exception", ast.Load()), error, [_report("undefined", ast.Name(error, ast.Load()))])
        return [ast.copy_location(ast.Try(kept, [handler], [], []), at)]

    # --- statements with parts ---------------------------------------------------------------------------------

    def visit_While(self, node: ast.While) -> ast.stmt | list[ast.stmt]:
        return self._loop(node)

    def visit_For(self, node: ast.For) -> ast.stmt | list[ast.stmt]:
        return self._loop(node)

    def _loop(self, node: ast.While | ast.For) -> ast.stmt | list[ast.stmt]:
        if not self.inside:
            node.body = [_report("step"), *self.block(node.body)]
            return node
        self.count += 1
        record = f"_sibon_loop{self.count}"
        outer = dict(self.loops)
        counter = loop_counter(node) if isinstance(node, ast.For) else None
        if isinstance(node, ast.For):
            self.loops[ast.unparse(node.iter)] = record
        block = loop_block(node)
        spec = block.body if block is not None else []
        invariants = [_tuple([self._clause(c.args[0]), function((), self.formula.of(c.args[0]))]) for c in clauses(spec, "invariant")]
        made = ast.Assign([ast.Name(record, ast.Store())], _method(MONITOR, "loop", self._clause(node)))
        head: list[ast.stmt] = [ast.Expr(_method(record, "head", _tuple(invariants)))]
        if self.owner is not None and assigns_part(node, self.owner):
            head.insert(0, _report("upheld", self._clause(node), _tuple([ast.Constant(self.owner)]), ast.Constant(self.owner)))
        leaving = copy.deepcopy(head)
        if isinstance(node, ast.While):
            measure = self._measure(clauses(spec, "decreases"))
            head.append(ast.Expr(_method(record, "turn", measure)))
            leaving.append(ast.Expr(_method(record, "turn", copy.deepcopy(measure), ast.Constant(True))))
        else:
            node.iter = ast.copy_location(_method(record, "over", node.iter), node.iter)
        node.body = [_report("step"), *head, *self.block(node.body)]
        node.orelse = leaving                                   # no loop of the language has an `else`, and `break` skips it
        if isinstance(node, ast.For) and counter is not None:
            node.orelse.insert(0, ast.Assign([ast.Name(counter, ast.Store())], _method(record, "following")))
        self.loops = outer
        return [ast.copy_location(made, node), node]

    def visit_Try(self, node: ast.Try) -> ast.stmt:
        self._parts(node)
        for handler in node.handlers:
            handler.body.insert(0, _report("check_origin"))
        return node

    def visit_Match(self, node: ast.Match) -> ast.stmt:
        return self._parts(node)

    def _parts(self, node: ast.stmt) -> ast.stmt:
        for part in (node, *getattr(node, "handlers", ()), *getattr(node, "cases", ())):
            for name in ("body", "orelse", "finalbody"):
                block: list[ast.stmt] = getattr(part, name, [])
                if block:
                    setattr(part, name, self.block(block) or [ast.Pass()])
        return node


class _Proof(Formula):
    """The statements of a proof block, in which `assert` is a claim and does not stop anything.

    A variable keeps the value that it got: later changes to the object do not affect it.
    """

    def __init__(self, outer: Instrument) -> None:
        super().__init__(outer.params, outer.loops, ast.Name(MARK, ast.Load()))
        self.outer = outer

    def block(self, body: Sequence[ast.stmt]) -> list[ast.stmt]:
        return [typing.cast(ast.stmt, self.visit(s)) for s in body]

    def visit_Assert(self, node: ast.Assert) -> ast.stmt:
        return self.outer.check(node)

    def visit_Assign(self, node: ast.Assign) -> ast.stmt:
        node.value = _method(MONITOR, "copy", typing.cast(ast.expr, self.visit(node.value)))
        return node

    def visit_AnnAssign(self, node: ast.AnnAssign) -> ast.stmt:
        if node.value is not None:
            node.value = _method(MONITOR, "copy", typing.cast(ast.expr, self.visit(node.value)))
        return node

    def visit_Expr(self, node: ast.Expr) -> ast.AST:
        inert = clauses([node], "assume", "invariant", "decreases")
        return ast.copy_location(ast.Pass(), node) if inert else self.generic_visit(node)

    def visit_For(self, node: ast.For) -> ast.stmt:
        node.iter = typing.cast(ast.expr, self.visit(node.iter))
        node.body = [_report("step"), *self.block(node.body)]
        return node
