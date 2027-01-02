"""Statement rules and the entry point of the types stage."""
from __future__ import annotations

import ast
import copy
from collections.abc import Generator, Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field, replace

from sibon.tool.diag import Diagnostic, Fix
from sibon.tool.source import SourceFile
from sibon.tool.surface.agree import complete
from sibon.tool.surface.inherit import is_family
from sibon.tool.surface.blocks import (
    FunctionNode, LoopNode, Position, body_after_docstring, bound_names, contract_block, is_rule, is_spec_block, loop_block, parse_program, position,
)
from sibon.tool.surface.plain import is_made
from sibon.tool.surface.names import CHANGING, RAISABLE, SPECIAL_OPERATORS
from sibon.tool.types import table
from sibon.tool.types.accessors import expand
from sibon.tool.types.exprs import Expressions, is_a, is_empty, is_none, placed
from sibon.tool.types.flow import BELOW, Path, State, join
from sibon.tool.types.patterns import WILD, Built, Either, Pattern, member_key, missing, option_key
from sibon.tool.types.escapes import Exits, Handlers, escapes
from sibon.tool.types.starts import ROUNDS, Starts, empty_variables
from sibon.tool.types.symbols import (
    Collector, EnumInfo, ExceptionInfo, Function, Module, ParamInfo, RecordInfo, Reporter, field_defaults, int_literal, loop_counter,
)
from sibon.tool.types.ty import (
    BOOL, INT, NONE, STR, UNKNOWN, Cap, Choice, DequeOf, DictOf, Exc, Fn, ListOf, MapView, Member, Prim, Record, SeqView, SetOf, TupleFix, TupleOf, Ty,
    Union, Unknown, Var, element, erased, factory, has_capability, is_subtype, is_value, members, plain, read_only, runtime_class, show, union, without,
)
from sibon.tool.types.unread import unread


def _evaluated_first(stmt: ast.stmt) -> Iterator[tuple[ast.Call, bool]]:
    """The calls before which Python evaluates nothing of the statement that matters, except their own arguments.

    They can change an object. A variable that Python has read before is the same object afterwards, and so is `x.items` unless the call is
    one of the program, which can put another object there. The flag says whether only variables and constants were read.
    """
    alone = True

    def read(parts: Iterable[ast.expr]) -> ast.expr | None:
        """The first part of some that is more than a variable, a field or a constant."""
        nonlocal alone
        for part in parts:
            if not isinstance(part, (ast.Name, ast.Constant)):
                place = part
                while isinstance(place, ast.Attribute):
                    place = place.value
                if not isinstance(place, ast.Name):
                    return part
                alone = False
        return None

    part: ast.expr | None = None
    match stmt:
        case ast.Expr(value) | ast.Assign(_, value) | ast.Return(value) | ast.If(value) | ast.Match(value):
            part = value
        case ast.AnnAssign(value=value) | ast.AugAssign(target=ast.Name() | ast.Attribute(value=ast.Name()), value=value):
            part = value                                           # Python has read `x.n`, see `_augmented_assign`
        case _:
            pass
    while part is not None:
        match part:
            case ast.Call(func, args, keywords):
                yield part, alone
                part = read([*([func.value] if isinstance(func, ast.Attribute) else []), *args, *(k.value for k in keywords)])
            case ast.BinOp(left, _, right) | ast.Compare(left, [_], [right]) | ast.Subscript(left, right):
                part = read((left, right))
            case ast.Attribute(value) | ast.Compare(value) | ast.UnaryOp(_, value) | ast.IfExp(value) | ast.BoolOp(_, [value, *_]) \
                    | ast.FormattedValue(value) | ast.Starred(value):
                part = value
            case ast.Tuple(parts) | ast.List(parts):
                part = read(parts)
            case ast.JoinedStr(values):
                part = next((v for v in values if isinstance(v, ast.FormattedValue)), None)
            case _:
                part = None


def _built(literal: ast.expr, ty: Ty) -> Ty:
    """The type of a literal for which an annotation promises only a read-only type."""
    match literal, ty:
        case ast.List(), SeqView(elem):
            return ListOf(elem)
        case ast.Tuple(), SeqView(elem):
            return TupleOf(elem)
        case ast.Dict(), MapView(key, value):
            return DictOf(key, value)
        case _:
            return ty


@dataclass(frozen=True, slots=True)
class TypedModule:
    """The result of the stage: what later stages need, and the diagnostics."""
    tree: ast.Module
    module: Module
    expr_types: Mapping[ast.expr, Ty]
    capture_types: Mapping[ast.MatchAs, Ty]                         # of the names that patterns bind
    local_types: Mapping[str, Mapping[str, Ty]]                     # declared types of the variables of each function
    calls: Mapping[str, set[str]]                                   # call graph, with mentions as a value
    diagnostics: tuple[Diagnostic, ...]
    replaced: Mapping[str, tuple[str, ...]]                         # functions whose calls are replaced, and their callers, see `accessors.py`
    passed: frozenset[Position]                                     # function values that can fail, which are lambdas now


@dataclass
class _Loop:
    breaks: list[State | None] = field(default_factory=list[State | None])


def check_types(src: SourceFile) -> TypedModule:
    """Check a module that the syntax stage has accepted."""
    tree, problems = parse_program(src)
    diagnostics: list[Diagnostic] = []

    def emit(code: str, node: ast.AST, message: str, fix: Fix | None) -> None:
        diagnostics.append(Diagnostic(code, src.span(node), message, fix))

    reporter = Reporter(emit)
    for code, node, message in problems:                           # the syntax stage has seen only one file
        reporter.report(code, node, message)
    collector = Collector(src, tree, reporter)
    module = collector.collect()
    replaced = expand(module) if not diagnostics else {}
    checker = Checker(src, collector, reporter)
    checker.check_module()
    mentioned = {name for called in checker.calls.values() for name in called}
    for call, name, message in checker.misfits if not diagnostics else ():
        reporter.report("S410", call, f"`{name}` does not work for these types: {message}")
    passed = frozenset(position(node) for node, made in checker.meant.items() if isinstance(made, ast.Lambda))
    if (checker.meant or checker.tests) and not diagnostics:
        calls = _Calls(dict(checker.meant), dict(checker.tests))
        for node in (tree, *(fn.node for fn in module.everything.values()), *(r.node for r in module.records.values())):
            calls.visit(node)
    for arg in unread((f.node for f in module.everything.values() if f.supported and not f.trusted), checker.expr_types) if not diagnostics else ():
        reporter.later(arg, "an argument that the checker did not look at")
    ordered = sorted(dict.fromkeys(diagnostics), key=lambda d: (d.span.line, d.span.col, d.code))
    typed = TypedModule(tree, module, checker.expr_types, checker.capture_types, checker.local_types, checker.calls,
                        tuple(ordered), {n: callers for n, callers in replaced.items() if n not in mentioned}, passed)
    return _erase(typed) if module.newtypes or not {"defaultdict", "deque"}.isdisjoint(module.vocabulary.values()) else typed


class _Calls(ast.NodeTransformer):
    """Makes every use of a property or a special method a call, and every condition a `bool`, for the later stages."""

    def __init__(self, meant: dict[ast.AST, ast.AST], tests: dict[ast.AST, ast.AST]) -> None:
        self.meant = meant
        self.tests = tests

    def visit(self, node: ast.AST) -> ast.AST:
        test = self.tests.pop(node, None)
        return self.generic_visit(self.meant.pop(node, node) if test is None else test)


def _erase(typed: TypedModule) -> TypedModule:
    """The module as later stages see it: a value of a `NewType` is a value of its base."""
    def params(found: Iterable[ParamInfo]) -> tuple[ParamInfo, ...]:
        return tuple(replace(p, ty=erased(p.ty)) for p in found)

    def functions(found: Mapping[str, Function]) -> dict[str, Function]:
        return {n: replace(f, params=params(f.params), result=erased(f.result), types=tuple(map(erased, f.types))) for n, f in found.items()}

    m = typed.module
    module = replace(
        m, functions=functions(m.functions),
        records={n: replace(r, fields=params(r.fields), methods=functions(r.methods)) for n, r in m.records.items()},
        enums={n: replace(e, methods=functions(e.methods)) for n, e in m.enums.items()},
        capabilities={n: replace(c, methods=functions(c.methods)) for n, c in m.capabilities.items()},
        exceptions={n: e if e.fields is None else replace(e, fields=params(e.fields)) for n, e in m.exceptions.items()},
        constants={n: erased(t) for n, t in m.constants.items()})
    return replace(typed, module=module, expr_types={e: erased(t) for e, t in typed.expr_types.items()},
                   capture_types={c: erased(t) for c, t in typed.capture_types.items()},
                   local_types={f: {n: erased(t) for n, t in names.items()} for f, names in typed.local_types.items()})


def _declared(fn: Function) -> Iterator[str]:
    """The exceptions in the contract of a function."""
    block = contract_block(fn.node)
    for clause in block.body if block is not None else ():
        match clause:
            case ast.Expr(ast.Call(ast.Name("raises"), [ast.Name(exception), *_])):
                yield exception
            case _:
                pass


class Checker(Expressions):
    def __init__(self, src: SourceFile, collector: Collector, reporter: Reporter, trial: Starts | None = None) -> None:
        super().__init__(src, collector, reporter)
        self.trial = trial
        self.starts = trial or self.starts
        self.loops: list[_Loop] = []
        self.local_types: dict[str, dict[str, Ty]] = {}
        self.with_defaults: set[ast.stmt] = set()               # statements that follow the steps which add their defaults
        self.result: Ty = NONE
        self.node: FunctionNode

    # --- modules and functions ----------------------------------------------------------------------

    def check_module(self) -> None:
        for node in self.module.constant_nodes:
            self._constant_definition(node)
        for name in self.annotations.limits:
            if self.module.constants.get(name.id, UNKNOWN) not in (INT, UNKNOWN) or name.id not in self.module.constants:
                self.report("S404", name, f"`{name.id}` is not an integer constant")
        classes: list[RecordInfo | ExceptionInfo] = [*self.module.records.values(), *self.module.exceptions.values()]
        for info in classes:
            if not isinstance(info, RecordInfo) or info.types == info.params:
                self._check_field_defaults(info)
        for fn in self.module.written.values():
            if fn.supported:
                self.check_function(fn)
        self._check_instances()
        self._find_escapes()
        self._check_function_value_cycles()
        self._check_trusted_contracts()
        self._check_invariants()

    def _find_escapes(self) -> None:
        """Add the exceptions that functions raise without a clause to their signatures (see `escapes`)."""
        everything = self.module.everything
        declared = {n: frozenset(e for name in _declared(fn) for e in self.module.raised_as(name)) for n, fn in everything.items()}
        exits = {n: self.exits.get(n) or self.exits.get(fn.origin or "") or Exits()
                 for n, fn in everything.items() if not (fn.trusted or fn.ghost or fn.invariant or complete(fn.node))}
        exits |= {n: Exits(e.raised, set(), e.again) for n, e in exits.items() if not everything[n].params}     # no argument can be to blame
        for name, fn in everything.items():                     # a rule is only about the calls that are not refused
            if name in exits and fn.params and is_rule(name, fn.node):
                refused = {(e, tries) for called, tries in exits[name].called for e in declared.get(called, ())}
                exits[name] = replace(exits[name], raised=exits[name].raised | refused)
        found = escapes(exits, lambda name, exception: exception in declared[name])
        classes: list[RecordInfo | EnumInfo] = [*self.module.records.values(), *self.module.enums.values()]
        for functions in (self.module.functions, *(c.methods for c in classes)):
            for key, fn in functions.items():
                if found.get(fn.name):
                    functions[key] = replace(fn, raises=True, escapes=found[fn.name])
        everything = self.module.everything
        for name, node, code, message in self.quiet:
            if everything[name].raises:
                self.report(code, node, message)
        for value, (name, call) in self.failing.items():
            if everything[name].raises:
                self.meant[value] = call

    def _check_instances(self) -> None:
        """An instance is as correct as the generic function, unless the types that it is for do not fit there."""
        while self.instances or self.annotations.made:
            if self.annotations.made:
                use, info, wrong = self.annotations.made.pop()
                with self.reporter.captured() as found:
                    self._check_field_defaults(info)
                self.misfits += [(use, info.ty.cls, message) for _, _, message, _ in (*wrong, *found)][:1]
                for method in info.methods.values():
                    self.calls[method.name] = {method.origin or ""}     # its proof is the one of the generic class
                    self.instances.append((use, method, []))
                continue
            call, instance, wrong = self.instances.pop()
            if not instance.supported:
                continue
            with self.reporter.captured() as found:
                self.check_function(instance)
            self.misfits += [(call, instance.origin or "", message) for _, _, message, _ in (*wrong, *found)][:1]

    def _check_field_defaults(self, info: RecordInfo | ExceptionInfo) -> None:
        if info.node is not None:
            types = {f.name: f.ty for f in info.fields or ()}
            with self.annotations.naming(info.type_names if isinstance(info, RecordInfo) else {}):
                self._check_defaults([(s.value, types.get(s.target.id)) for s in info.node.body
                                      if isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name)
                                      and s.value is not None and not self.annotations.is_field_call(s.value)], info)

    def _constant_definition(self, node: ast.Assign | ast.AnnAssign) -> None:
        target = node.targets[0] if isinstance(node, ast.Assign) else node.target
        assert isinstance(target, ast.Name) and node.value is not None
        if target.id in self.annotations.early:
            self.module.constants[target.id] = UNKNOWN
            return
        ty = self.annotations.constant_type(node.annotation) if isinstance(node, ast.AnnAssign) else None
        if ty is None:
            ty = self.infer(node.value)
            ty = read_only(ty) if isinstance(node.value, (ast.List, ast.Dict)) else self.storable(node.value, ty)
        else:
            self.check(node.value, _built(node.value, ty))
            ty = read_only(ty)
        parts = (ty.elem,) if isinstance(ty, SeqView) else (ty.key, ty.value) if isinstance(ty, MapView) else (ty,)
        if not all(map(is_value, parts)):
            self.report("S407", node, f"the constant `{target.id}` has the type `{show(ty)}`, which has mutable parts")
            ty = UNKNOWN
        self.module.constants[target.id] = ty

    def _check_defaults(self, defaults: Iterable[tuple[ast.expr, Ty | None]], owner: RecordInfo | ExceptionInfo | None) -> None:
        """Defaults are evaluated by the definition, so in a class they see its members."""
        self.enter_function("<module>", ())
        members = {*(f.name for f in owner.fields or ()), *(owner.methods if isinstance(owner, RecordInfo) else ())} if owner is not None else set[str]()
        for value, ty in defaults:
            for name in (n for n in ast.walk(value) if isinstance(n, ast.Name)):
                if owner is not None and name.id in members:
                    self.report("S403", name, f"in the body of `{owner.name}`, `{name.id}` can mean the member of the "
                                              f"class or the module-level name; use a different name")
            if ty is not None:
                self.check(value, ty)

    def check_function(self, fn: Function) -> None:
        owner = self.module.records.get(fn.name.rpartition(".")[0])
        names = {**(owner.type_names if owner is not None else {}), **dict(zip(fn.type_names, fn.types, strict=True))}
        with self.annotations.naming(names):
            self._check_function(fn)

    def _check_function(self, fn: Function) -> None:
        args = fn.node.args
        by_name = {p.name: p.ty for p in fn.params}
        positional = args.posonlyargs + args.args
        pairs = list(zip(positional[len(positional) - len(args.defaults):], args.defaults, strict=True))
        pairs += [(a, d) for a, d in zip(args.kwonlyargs, args.kw_defaults, strict=True) if d is not None]
        self._check_defaults(((d, by_name.get(a.arg)) for a, d in pairs),
                             self.module.records.get(fn.name.rpartition(".")[0]))

        body = body_after_docstring(fn.node.body)
        self.enter_function(fn.name, fn.params, frozenset() if fn.trusted else bound_names(body))
        self.calls.setdefault(fn.name, set())
        self.loops = []
        self.result = fn.result
        self.node = fn.node
        self.lent = frozenset(p.name for p in fn.params if p.mode == "ro") - bound_names(body)
        block = contract_block(fn.node)
        if block is not None:
            self._contract(block, fn)
            body = body[1:]
        self.local_types[fn.name] = self.declared
        if fn.trusted:
            return
        self.ghost = fn.ghost or fn.invariant
        self.old_allowed = fn.lemma
        if self.trial is None:
            self.starts = self._start_types(fn, body)
        falls_through = self.block(body)
        self._check_capabilities(fn)
        if falls_through and fn.result not in (NONE, UNKNOWN):
            last = body[-1] if body else fn.node
            self.report("S421", last, f"`{fn.node.name}` can reach its end without returning a `{show(fn.result)}`")

    def _start_types(self, fn: Function, body: Sequence[ast.stmt]) -> Starts:
        """The types of the variables that start empty, by trials that report nothing and leave nothing behind."""
        shapes = empty_variables(body, lambda value: is_none(value) or is_empty(value))
        known: dict[str, Ty] = {}
        module, made = self.module, len(self.annotations.made)
        for _ in range(ROUNDS):
            if len(known) == len(shapes):
                break
            functions, records = dict(module.functions), dict(module.records)
            trial = Checker(self.src, self.annotations, self.reporter, Starts(shapes, known))
            with self.reporter.captured():
                trial._check_function(replace(fn, node=copy.deepcopy(fn.node)))
            for now, before in ((module.functions, functions), (module.records, records)):
                for name in now.keys() - before.keys():
                    del now[name]
            del self.annotations.made[made:]
            if not (found := trial.starts.found()):
                break
            known |= found
        return Starts({}, known)

    def _check_capabilities(self, fn: Function) -> None:
        """A capability is always the parameter that it came in with, so every call says which one it goes to."""
        parameters = {p.name for p in fn.params if isinstance(p.ty, Cap)}
        for node in ast.walk(fn.node):
            match node:
                case ast.Name(name, ast.Store()):
                    wrong = name in parameters
                case ast.MatchAs():
                    wrong = has_capability(self.capture_types.get(node, NONE))
                case ast.expr() if not isinstance(node, ast.Name):
                    wrong = has_capability(self.expr_types.get(node, NONE))
                case _:
                    wrong = False
            if wrong:
                self.report("S406", node, "a capability can only be passed on, by the name of the parameter: it cannot be stored, chosen or bound again")

    def _check_function_value_cycles(self) -> None:
        """S418: passing a function as a value inside its own call-graph component hides a recursion."""
        component = components(self.calls)
        for function, target, node in self.mentions:
            if component.get(function) == component.get(target):
                self.report("S418", node, f"`{target}` is passed as a value inside a function it can reach, so this "
                                          f"recursion would escape the termination check; call it directly")

    def _check_trusted_contracts(self) -> None:
        """S428: a contract that leads back to its own function could be a contradiction, such as f(x) == f(x) + 1."""
        for fn in self.module.functions.values():
            if fn.trusted and fn.name in self._reachable(fn.name):
                self.report("S428", fn.node, f"the contract of `{fn.name}` can call `{fn.name}`")

    def _check_invariants(self) -> None:
        """Python has to know whether an object that it makes is one of its class, and it cannot decide every `forall`."""
        for method in (m for record in self.module.records.values() for m in record.invariants):
            for name in sorted({method.name, *self._reachable(method.name)} & self.unbounded.keys()):
                self.reporter.later(self.unbounded[name], "`forall` and `exists` in a class invariant")

    def _reachable(self, function: str) -> set[str]:
        found: set[str] = set()
        waiting = [*self.calls.get(function, ())]
        while waiting:
            name = waiting.pop()
            if name not in found:
                found.add(name)
                waiting += self.calls.get(name, ())
        return found

    # --- specifications -------------------------------------------------------------------------------

    @contextmanager
    def specification(self, old: bool) -> Generator[None]:
        saved = self.ghost, self.old_allowed
        self.ghost, self.old_allowed = True, old
        try:
            yield
        finally:
            self.ghost, self.old_allowed = saved

    def _contract(self, block: ast.If, fn: Function) -> None:
        changes = [(p.name, BELOW) for p in fn.params if p.mode != "ro"]
        for call in _clauses(block):
            name = call.func.id if isinstance(call.func, ast.Name) else ""
            args = call.args
            if name == "requires" and self.arguments(call, 1, 1):
                with self.specification(old=False):
                    holds, _ = self.condition(args[0])
                self.state = holds or self.state
            elif name == "decreases":
                self._measure(call)
            elif name == "ensures" and self.arguments(call, 1, 1):
                self._postcondition(args[0], fn.result, changes)
            elif name == "raises" and self.arguments(call, 1, 2, ("then",)):
                self._raises_clause(call, changes)
            elif name == "diverges":
                self.reporter.later(call, "`diverges()`")

    def _postcondition(self, expr: ast.expr, result: Ty, changes: Iterable[Path]) -> None:
        """What `requires` says about the type of a field is true before the call. The function can change the field."""
        self.in_postcondition = True
        with self.specification(old=True), self.under(self.state.forget(changes)):
            if isinstance(expr, ast.Lambda):
                names = [a.arg for a in expr.args.posonlyargs + expr.args.args]
                if len(names) != 1:
                    self.report("S415", expr, "the lambda takes one parameter")
                else:
                    with self.scope({names[0]: result}):
                        self.condition(expr.body)
            else:
                self.condition(expr)
        self.in_postcondition = False

    def _raises_clause(self, call: ast.Call, changes: Iterable[Path]) -> None:
        info = self._exception_class(call.args[0])
        if len(call.args) == 2:
            with self.specification(old=False):
                self.condition(call.args[1])
        for kw in call.keywords:
            self._postcondition(kw.value, Exc(info.name) if info is not None else UNKNOWN, changes)

    def _measure(self, call: ast.Call) -> None:
        with self.specification(old=False):
            for arg in call.args:
                ty = self.infer(arg)
                if ty in (BOOL, NONE) or isinstance(ty, (Fn, Cap, Choice)) or any(isinstance(t, Var) for t in members(ty)):
                    self.report("S410", arg, f"a measure is an integer or a value that has parts, not `{show(ty)}`")

    def _loop_specification(self, loop: LoopNode) -> list[ast.stmt]:
        """Check the clauses at the start of a loop, and return the rest of its body."""
        block = loop_block(loop)
        if block is None:
            return loop.body
        for call in _clauses(block):
            if isinstance(call.func, ast.Name) and call.func.id == "decreases":
                self._measure(call)
            elif self.arguments(call, 1, 1):
                with self.specification(old=True):
                    self.condition(call.args[0])
        return loop.body[1:]

    def _proof_block(self, stmts: list[ast.stmt]) -> None:
        """Ghost statements. What they establish is not visible to executable code."""
        before = self.state
        with self.specification(old=True):
            live = self.block(stmts)
        self.state = before.bind(bound_names(stmts)) if live else before

    # --- statements -----------------------------------------------------------------------------------

    def block(self, stmts: Sequence[ast.stmt]) -> bool:
        """Check statements in order. Returns whether the end can be reached."""
        for i, stmt in enumerate(stmts):
            if not self.statement(stmt):
                self._unreachable(stmts[i + 1:])
                return False
        return True

    def _unreachable(self, stmts: Sequence[ast.stmt]) -> None:
        if stmts and is_made(stmts[0]) and stmts[0] is self.node.body[-1]:
            self.node.body.pop()
        elif stmts:
            self.report("S426", stmts[0], "this statement can never run")

    def _branch(self, state: State | None, stmts: Sequence[ast.stmt]) -> State | None:
        """The state at the end of a block entered in `state`. None: not reached."""
        if state is None:
            if len(stmts) != 1 or not self._is_assert_never(stmts[0]):
                self._unreachable(stmts)
            return None
        self.state = state
        return self.state if self.block(stmts) else None

    def _is_assert_never(self, stmt: ast.stmt) -> bool:
        return isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name) \
            and self.is_builtin(stmt.value.func.id) and self.module.vocabulary.get(stmt.value.func.id) == "assert_never"

    def _continue(self, state: State | None) -> bool:
        if state is None:
            return False
        self.state = state
        return True

    def statement(self, stmt: ast.stmt) -> bool:
        if (made := self._by_class(stmt) or self._by_default(stmt) or self._with_defaults(stmt)) is not None:
            return self.statement(made)
        self.first.update(_evaluated_first(stmt))
        match stmt:
            case ast.Expr():
                return self._expression_statement(stmt.value)
            case ast.Assign():
                self._assign(stmt.targets[0], stmt.value)
            case ast.AnnAssign():
                self._annotated_assign(stmt)
            case ast.AugAssign():
                self._augmented_assign(stmt)
            case ast.Return():
                self._return(stmt)
                return False
            case ast.Raise():
                self._raise(stmt)
                return False
            case ast.If():
                if is_spec_block(stmt):
                    self._proof_block(stmt.body)
                    return True
                holds, fails = self.condition(stmt.test)
                return self._continue(join((self._branch(holds, stmt.body), self._branch(fails, stmt.orelse))))
            case ast.While():
                return self._while(stmt)
            case ast.For():
                return self._for(stmt)
            case ast.Match():
                return self._match(stmt)
            case ast.Try():
                return self._try(stmt)
            case ast.Assert():
                holds, _ = self.condition(stmt.test)
                if stmt.msg is not None:
                    self.check(stmt.msg, STR)
                return self._continue(holds)
            case ast.Break():
                self.loops[-1].breaks.append(self.state)
                return False
            case ast.Continue():
                return False
            case ast.Pass():
                pass
            case ast.With():
                self.reporter.later(stmt, "`with`")
            case _:
                self.reporter.later(stmt, f"`{type(stmt).__name__}` statements")
        return True

    def _by_class(self, stmt: ast.stmt) -> ast.stmt | None:
        """A statement that changes an object of several classes: `if isinstance(x, A): x.n = 1`, `else: x.n = 1`."""
        match stmt:
            case ast.Expr(value=ast.Call(func=ast.Attribute() as place)) | ast.Assign(targets=[place]) | ast.AugAssign(target=place):
                pass
            case _:
                return None
        parts: list[ast.Attribute] = []
        part = place
        while isinstance(part, (ast.Attribute, ast.Subscript)):
            if isinstance(part, ast.Attribute) and self.path(part.value) is not None:
                parts.insert(0, part)
            part = part.value
        for part in parts:
            with self.reporter.captured():
                ty = self.infer(part.value)
            if self.each_has(ty, part.attr, fields=not isinstance(stmt, ast.Expr) or part is not place):
                made: ast.stmt = copy.deepcopy(stmt)
                for member in members(ty)[-2::-1]:
                    made = ast.If(is_a(part.value, member), [copy.deepcopy(stmt)], [made])
                placed(made, stmt)
                self.meant[stmt] = made
                return made
        return None

    def _by_default(self, stmt: ast.stmt) -> ast.stmt | None:
        """`d.setdefault(k, []).append(x)` is `if k not in d: d[k] = []` and `d[k].append(x)`: the reference is used at once.

        The same holds for `heappush(d.setdefault(k, []), x)` and `insort`, and for `row = d.setdefault(k, [])`.
        """
        function: ast.expr | None = None
        method = ""
        args: list[ast.expr] = []
        keywords: list[ast.keyword] = []
        match stmt:
            case ast.Assign([ast.Name()], ast.Call(ast.Attribute(place, "setdefault"), [key, new], [])):
                pass
            case ast.Expr(ast.Call(ast.Attribute(ast.Call(ast.Attribute(place, "setdefault"), [key, new], []), method), args, keywords)):
                pass
            case ast.Expr(ast.Call(ast.Name(name) as function, [ast.Call(ast.Attribute(place, "setdefault"), [key, new], []), *args], keywords)) \
                    if self.is_builtin(name) and self.module.vocabulary.get(name) in CHANGING:
                pass
            case _:
                return None
        with self.reporter.captured():
            ty = self.infer(place)
            self.infer(key)                                     # then a property is no path, and is evaluated once
        simple = self.path(place) is not None or self.path(key) is not None or isinstance(key, ast.Constant)
        if not isinstance(ty, DictOf) or is_value(ty.value) or not simple or not self._is_steady(place) or not is_empty(new):
            return None
        first, again = self._once(key)
        entry = ast.Subscript(place, again, ast.Load())
        use: ast.stmt = ast.Assign(stmt.targets, entry) if isinstance(stmt, ast.Assign) else \
            ast.Expr(ast.Call(ast.Attribute(copy.deepcopy(entry), method, ast.Load()), args, keywords)) if function is None else \
            ast.Expr(ast.Call(function, [copy.deepcopy(entry), *args], keywords))
        made = ast.If(ast.Compare(first, [ast.NotIn()], [place]), [ast.Assign([ast.Subscript(place, again, ast.Store())], new)], [])
        both = ast.If(ast.Constant(True), [made, use], [])
        placed(both, stmt)
        self.meant[stmt] = both
        return both

    def _is_steady(self, place: ast.expr) -> bool:
        """Whether a place is the same one each time that it is evaluated: `self.rooms[n].notes`."""
        match place:
            case ast.Subscript(value, ast.Constant()):
                return self._is_steady(value)
            case ast.Subscript(value, index):
                return self.path(index) is not None and self._is_steady(value)
            case ast.Attribute(value) if place not in self.meant:
                return self._is_steady(value)
            case _:
                return self.path(place) is not None

    def _with_defaults(self, stmt: ast.stmt) -> ast.stmt | None:
        """`d[k] += 1` for a `defaultdict` is `if k not in d: d[k] = 0` and `d[k] += 1`.

        The same holds for every `d[k]` in the statement before which Python evaluates nothing that can fail or change something.
        """
        if self.ghost or stmt in self.with_defaults or "defaultdict" not in self.module.vocabulary.values() or is_spec_block(stmt):
            return None
        same = copy.copy(stmt)
        for name in ("value", "test", "iter", "subject", "target", "targets"):
            if isinstance(getattr(stmt, name, None), (ast.expr, list)):
                setattr(same, name, copy.deepcopy(getattr(stmt, name)))
        steps: list[ast.stmt] = []
        with self.reporter.captured():
            self._add_defaults(same, steps)
        if not steps:
            return None
        self.with_defaults.add(same)
        both = ast.If(ast.Constant(True), [*steps, same], [])
        placed(both, stmt)
        self.meant[stmt] = both
        return both

    def _add_defaults(self, stmt: ast.stmt, steps: list[ast.stmt]) -> None:
        def add(expr: ast.Subscript) -> bool:
            """Whether what follows `expr` can still be moved behind another step."""
            if not harmless(expr.value):
                return False
            harmless(expr.slice)
            self.infer(expr.slice)
            ty = plain(self.infer(expr.value))
            if not isinstance(ty, DictOf) or not ty.filling or self.path(expr.value) is None or expr in self.filled or self._has_key(expr):
                return expr in self.filled
            made = factory(ty.value)
            if made is None or self.is_lent(expr.value):
                return False
            first, again = (expr.slice, copy.deepcopy(expr.slice)) if isinstance(expr.slice, ast.Constant) else self._once(expr.slice)
            expr.slice = again
            place = copy.deepcopy(expr.value)
            queue = next((name for name, word in self.module.vocabulary.items() if word == "deque"), "deque")
            empty = {"int": "0", "bool": "False", "str": "''", "list": "[]", "deque": f"{queue}()", "dict": "{}", "set": "set()"}
            new: ast.expr = ast.parse(empty[made], mode="eval").body
            for node in ast.walk(new):
                ast.copy_location(node, expr)
            entry = ast.Subscript(copy.deepcopy(place), copy.deepcopy(again), ast.Store())
            step = ast.If(ast.Compare(first, [ast.NotIn()], [place]), [ast.Assign([entry], new)], [])
            placed(step, expr)
            steps.append(step)
            self.filled.add(expr)
            return True

        def harmless(expr: ast.expr) -> bool:
            """Add the defaults that `expr` needs. The result says whether evaluating the rest of it can neither fail nor change anything."""
            match expr:
                case ast.Constant() | ast.Name():
                    return True
                case ast.Attribute(value):
                    ready = harmless(value)
                    self.infer(expr)
                    return ready and self.path(expr) is not None                # a property is a call
                case ast.Subscript(_, ast.Slice()):
                    return False
                case ast.Subscript():
                    return add(expr)
                case ast.BinOp(left, op, right):
                    return harmless(left) and harmless(right) and isinstance(op, (ast.Add, ast.Sub, ast.Mult)) \
                        and {plain(self.infer(left)), plain(self.infer(right))} == {INT}
                case ast.Compare(left, _, [right, *_]):
                    return harmless(left) and harmless(right) and False
                case ast.Tuple(parts) | ast.List(parts):
                    return all(map(harmless, parts))
                case ast.Starred(value):
                    return harmless(value)
                case ast.Call(func, args, keywords):
                    receiver = func.value if isinstance(func, ast.Attribute) else func
                    return harmless(receiver) and all(map(harmless, args)) and all(harmless(k.value) for k in keywords) and False
                case ast.UnaryOp(_, value) | ast.IfExp(value) | ast.BoolOp(_, [value, *_]):
                    return harmless(value) and False
                case ast.JoinedStr(parts):
                    first = next((p for p in parts if isinstance(p, ast.FormattedValue)), None)
                    return first is not None and harmless(first.value) and False
                case _:
                    return False

        match stmt:
            case ast.Expr(value) | ast.Return(ast.expr() as value) | ast.AnnAssign(value=ast.expr() as value) | ast.If(value) | ast.Match(value) \
                    | ast.For(iter=value):
                harmless(value)
            case ast.Assign([target], value):
                if harmless(value) and isinstance(target, ast.Subscript) and harmless(target.value):
                    harmless(target.slice)
            case ast.AugAssign(target, _, value):
                if harmless(target):
                    harmless(value)
            case _:
                pass

    def _expression_statement(self, expr: ast.expr) -> bool:
        if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
            return True
        if isinstance(expr, ast.Await):
            self.infer(expr)
            return True
        if not isinstance(expr, ast.Call):
            self.infer(expr)
            self.report("C409", expr, "this value is not used; assign it to `_` if only its exception matters")
            return True
        name = expr.func.id if isinstance(expr.func, ast.Name) else ""
        if name == "assume" and self.ghost:
            if self.arguments(expr, 1, 1):
                holds, _ = self.condition(expr.args[0])
                return self._continue(holds)
            return True
        if name in ("prove", "reveal") and self.ghost:
            self.reporter.later(expr, f"`{name}`")
            return True
        if name and self.is_builtin(name):
            if self.module.vocabulary.get(name) == "trace":
                if self.arguments(expr, 0, len(expr.args)):
                    methods = [m for c in (self.module.records, self.module.enums) for info in c.values() for m in info.methods]
                    shown = next((n for n in ("__str__", "__repr__") if n in methods), None)
                    for arg in expr.args:
                        if self.infer(arg) not in (INT, BOOL, STR, NONE, UNKNOWN) and shown is not None:
                            self.report("S415", arg, f"`trace` could call a `{shown}` of this program, unchecked; give it numbers and texts")
                return True
            if self.module.vocabulary.get(name) == "assert_never":
                self.call(expr)
                return False
        ty = self.call(expr, statement=True)
        self.expr_types[expr] = ty
        if self._is_pure_builtin(expr):
            self.report("C409", expr, f"`{self.text(expr.func)}` changes nothing and its result is not used; assign it "
                                      f"to `_` if only its exception matters")
        return True

    def _is_pure_builtin(self, expr: ast.Call) -> bool:
        if isinstance(expr.func, ast.Name):
            name = expr.func.id
            return self.is_builtin(name) and self.module.vocabulary.get(name) not in CHANGING
        if not isinstance(expr.func, ast.Attribute):
            return False
        method = table.methods(self.expr_types.get(expr.func.value, UNKNOWN)).get(expr.func.attr)
        return method is not None and not method.procedure

    def _value(self, expr: ast.expr, want: Ty | None) -> Ty:
        """The right side of an assignment or a returned value, where a procedure may be called."""
        if isinstance(expr, ast.Call) and (want is None or not self._check_shape(expr, want)):
            made = self.expected_object(expr, want) if want is not None else None
            ty = self.expr_types[expr] = self.call(expr, statement=True) if made is None else made
            if want is not None:
                self.require(expr, ty, want)
            return ty
        if want is None:
            return self.infer(expr)
        if isinstance(expr, ast.Call):
            self.expr_types[expr] = want
        else:
            self.check(expr, want)
        return want

    def _return(self, stmt: ast.Return) -> None:
        if stmt.value is None:
            if NONE not in members(self.result) and self.result != UNKNOWN:
                self.report("S410", stmt, f"`return` without a value in a function that returns `{show(self.result)}`")
            elif self.result != NONE and self.result != UNKNOWN:
                self.report("S421", stmt, "write `return None`")
        else:
            self._value(stmt.value, self.result)

    # --- assignment -----------------------------------------------------------------------------------

    def _declare(self, target: ast.Name, ty: Ty, value: ast.expr) -> None:
        if ty == NONE and is_none(value):
            self.report("C408", target, f"the type of `{target.id}` is not known from `None`; annotate it, such as "
                                        f"`{target.id}: int | None = None`")
            ty = UNKNOWN
        self.declared[target.id] = self.storable(value, ty)

    def _assign(self, target: ast.expr, value: ast.expr) -> None:
        if isinstance(target, ast.Tuple):
            self._assign_tuple(target, value)
        elif isinstance(target, ast.Name):
            self._assign_name(target, value)
        else:
            if self.starts.shapes:
                self.starts.holds(target, self.infer(value), self.infer)
            with self.reporter.captured(), self.under(self.state):
                want = self._store_type(target)
            self.check(value, want)
            self._store_type(target)                               # Python evaluates the target after the value
            self._stored(target, self._assigned_type(value, want))

    def _stored(self, target: ast.expr, ty: Ty) -> None:
        """A field has a new value. `ty` is what is known about it."""
        path = self.path(target)
        if path is not None and not isinstance(ty, Unknown):
            self.state = self.state.forget((path,)).narrow(path, ty)

    def _touched(self, stmts: Iterable[ast.stmt]) -> frozenset[str | Path]:
        """The names and the fields that statements can change."""
        stmts = list(stmts)
        found: set[str | Path] = set(bound_names(stmts))

        def add(expr: ast.expr, *below: str) -> None:
            path = self.path(expr)
            if path is not None:
                found.add((*path, *below))

        functions = {f.name for f in self.module.functions.values() if f.procedure}
        methods = {name for info in self.module.records.values() for name, m in info.methods.items() if m.procedure}
        for node in (n for s in stmts for n in ast.walk(s)):
            if isinstance(node, ast.Attribute) and isinstance(node.ctx, ast.Store):
                add(node)
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Attribute) and node.func.attr in methods:
                    add(node.func.value, BELOW)
                elif not isinstance(node.func, ast.Name) or node.func.id not in functions:
                    continue
                for arg in (*node.args, *(kw.value for kw in node.keywords)):
                    add(arg, BELOW)
        return frozenset(found)

    def _assign_name(self, target: ast.Name, value: ast.expr) -> None:
        name = target.id
        if name == "_":
            self._value(value, None)
            return
        declared = self._declared_type(name)
        if self.starts.is_open(target):
            if not is_empty(value):
                self.starts.holds(target, self.infer(value), self.infer)
            declared = self.declared[name] = UNKNOWN
        ty = self._value(value, declared)
        if declared is None:
            self._declare(target, ty, value)
        self._bind(name, ty if declared is None else self._assigned_type(value, declared))

    def _declared_type(self, name: str) -> Ty | None:
        """The type of a variable, and None before its first assignment."""
        if name not in self.declared and name in self.starts.known:
            self.declared[name] = self.starts.known[name]
        return self.declared.get(name)

    def _assigned_type(self, value: ast.expr, declared: Ty) -> Ty:
        """What is known about a union variable right after an assignment."""
        if not isinstance(declared, Union):
            return declared
        if is_none(value):
            return NONE
        ty = self.expr_types.get(value, declared)
        if not isinstance(value, ast.Call) and ty == declared:
            shapes = {"List": "list", "ListComp": "list", "Tuple": "tuple", "Dict": "dict", "DictComp": "dict",
                      "Set": "set", "SetComp": "set"}
            shape = shapes.get(type(value).__name__)
            return next((m for m in declared.members if runtime_class(m) == shape), declared)
        return ty if ty in declared.members or isinstance(ty, Union) else declared

    def _bind(self, name: str, ty: Ty) -> None:
        self.state = self.state.bind((name,))
        if ty != self.declared[name] and not isinstance(ty, Unknown):
            self.state = self.state.narrow((name,), ty)

    def _field_type(self, target: ast.Attribute) -> Ty:
        """The type a field accepts that is assigned to."""
        base = self.infer(target.value)
        if not isinstance(base, Record):
            if not isinstance(base, Unknown):
                self._no_member(target, base)
            return UNKNOWN
        ty = self.module.records[base.name].field_type(target.attr)
        if ty is None:
            self.report("S414", target, f"`{base.name}` has no field `{target.attr}`")
        elif not base.mutable:
            self.report("S414", target, f"`{base.name}` is immutable; use `replace(...)` to build a changed copy")
        elif not self.is_place(target):
            self.report("S415", target, "assign to a field of a variable, not of a temporary value")
        elif self.ghost:
            self.report("S424", target, "a proof cannot change a value in place")
        else:
            self.expr_types[target] = ty
            return ty
        return UNKNOWN

    def _store_type(self, target: ast.expr) -> Ty:
        """The type an element or a field accepts."""
        if isinstance(target, ast.Attribute):
            return self._field_type(target)
        if not isinstance(target, ast.Subscript):
            self.report("S414", target, "cannot assign to this expression")
            return UNKNOWN
        base = self.infer(target.value)
        if isinstance(base, (ListOf, DequeOf, DictOf)):
            if not self.is_place(target):
                self.report("S415", target, "assign to an element of a variable, not of a temporary value")
            if self.ghost:
                self.report("S424", target, "a proof cannot change a value in place")
            self.check(target.slice, base.key if isinstance(base, DictOf) else INT)
            return base.value if isinstance(base, DictOf) else base.elem
        self.infer(target.slice)
        if isinstance(base, (SeqView, MapView)):
            self.report("S414", target, f"`{show(base)}` is read-only; take a `Mut[...]` parameter to change it")
        elif not isinstance(base, Unknown):
            self.report("S414", target, f"`{show(base)}` does not support item assignment")
        return UNKNOWN

    def _assign_tuple(self, target: ast.Tuple, value: ast.expr) -> None:
        targets = target.elts
        if isinstance(value, ast.Tuple) and len(value.elts) == len(targets) \
                and not any(isinstance(t, ast.Tuple) for t in targets) and not any(isinstance(v, ast.Starred) for v in value.elts):
            # Every right side is evaluated before any target is stored, and each index after the targets before it.
            types: list[Ty] = []
            for t, v in zip(targets, value.elts, strict=True):
                with self.reporter.captured(), self.under(self.state):
                    want = self._declared_type(t.id) if isinstance(t, ast.Name) else self._store_type(t)
                    if self.starts.shapes and not is_empty(v):
                        self.starts.holds(t, self.infer(v), self.infer)
                if want is None:
                    types.append(self.infer(v))
                else:
                    self.check(v, want)
                    types.append(want)
            for t, v, ty in zip(targets, value.elts, types, strict=True):
                if not isinstance(t, ast.Name):
                    self._store_type(t)
                if isinstance(t, ast.Attribute):
                    self._stored(t, ty)
                if isinstance(t, ast.Name) and t.id != "_":
                    if t.id not in self.declared:
                        self._declare(t, ty, v)
                    self._bind(t.id, self.declared[t.id])
        else:
            ty = self._value(value, None)
            self._assign_parts(target, ty, value, self._parts(value, ty, len(target.elts)))

    def _parts(self, value: ast.expr, ty: Ty, count: int) -> tuple[Ty, ...] | None:
        """The parts of a text, a list or a tuple of any length. That there are `count` of them has to be proved."""
        elem = STR if plain(ty) == STR else element(ty) if isinstance(ty, (ListOf, DequeOf, TupleOf, SeqView)) else None
        if elem is None:
            return None
        self.require_copyable(value, ty)
        return (elem,) * count

    def _assign_parts(self, target: ast.Tuple, ty: Ty, value: ast.expr, parts: tuple[Ty, ...] | None = None) -> None:
        for t, part in zip(target.elts, parts or self.split(value, ty, len(target.elts)), strict=True):
            if isinstance(t, ast.Tuple):
                self._assign_parts(t, part, value)
                continue
            if isinstance(t, ast.Name):
                if t.id == "_":
                    continue
                self.expr_types[t] = part
                if self.starts.is_open(t):
                    self.starts.holds(t, part, self.infer)
                want = self.declared.setdefault(t.id, part)
                self._bind(t.id, want)
            else:
                want = self._store_type(t)
                self._stored(t, want)
            if not is_subtype(part, want):
                self.report("S403" if isinstance(t, ast.Name) else "S410", t,
                            f"`{self.text(t)}` has type `{show(want)}` and receives `{show(part)}`")

    def _annotated_assign(self, stmt: ast.AnnAssign) -> None:
        target = stmt.target
        if not isinstance(target, ast.Name):
            self.report("S404", target, "only a local name can be annotated")
            return
        ty = self.annotations.value_type(stmt.annotation)
        if target.id in self.declared:
            self.report("S403", target, f"`{target.id}` already has the type `{show(self.declared[target.id])}`; "
                                        f"annotate only the first assignment, or use another name")
        else:
            self.declared[target.id] = ty
        if stmt.value is not None:
            self._value(stmt.value, ty)
            self._bind(target.id, self._assigned_type(stmt.value, self.declared[target.id]))

    def _augmented_assign(self, stmt: ast.AugAssign) -> None:
        target, value = stmt.target, stmt.value
        if self.starts.shapes:
            self.starts.grows(target, value, self.infer, self.iterable)
        accepted = self._store_type(target) if not isinstance(target, ast.Name) else UNKNOWN
        current = accepted if isinstance(target, ast.Subscript) else self.infer(target)
        if isinstance(target, ast.Subscript) and isinstance(base := plain(self.infer(target.value)), DictOf) and base.filling:
            self.reads_default(target)
        own = SPECIAL_OPERATORS.get(type(stmt.op), "")
        if not is_value(plain(current)) and (isinstance(target, ast.Attribute) or not isinstance(plain(current), (ListOf, DequeOf, DictOf, SetOf))):
            for call, _ in _evaluated_first(stmt):
                self.first.pop(call, None)                          # a call can put another object into `x.items`; Python changes the old one
        if (own in self.methods_of(plain(current)) or self.each_has(current, own)) and self.path(target) is not None:
            if isinstance(target, ast.Name) and self.modes.get(target.id) == "mut":
                self._rebinds(target)
            made = self.meant.get(stmt)
            if not isinstance(made, ast.Assign):
                before = copy.deepcopy(target)
                for node in ast.walk(before):
                    if isinstance(node, (ast.Name, ast.Attribute)):
                        node.ctx = ast.Load()
                made = ast.copy_location(ast.Assign([target], ast.copy_location(ast.BinOp(before, stmt.op, value), stmt)), stmt)
                self.meant[stmt] = made
            self._assign(target, made.value)
            return
        if isinstance(current, ListOf) and isinstance(stmt.op, ast.Mult):
            self.report("S419", stmt, "`*=` on a list repeats it in place; write `xs = xs * n`")
            self.check(value, INT)
            return
        if isinstance(current, (ListOf, DequeOf, DictOf)) or isinstance(current, SetOf) and not current.frozen:
            if self.ghost:
                self.report("S424", stmt, "a proof cannot change a value in place")
            if isinstance(current, SetOf) and isinstance(stmt.op, (ast.BitOr, ast.BitAnd, ast.Sub, ast.BitXor)):
                self.check(value, current)
                return
            if isinstance(stmt.op, ast.Add if isinstance(current, (ListOf, DequeOf)) else ast.BitOr):
                self.check(value, current)
                self.require_copyable(stmt, current)
                return
        if isinstance(current, TupleOf) and isinstance(stmt.op, ast.Add):
            self.check(value, current)
            self.require_copyable(stmt, current)
            result: Ty = current
        else:
            result = self.operator(stmt, stmt.op, current, self.infer(value), target, value)
        if not isinstance(target, ast.Name):
            if not is_subtype(result, accepted):
                self.report("S410", stmt, f"`{self.text(target)}` has type `{show(accepted)}` and receives `{show(result)}`")
            self._stored(target, result)
        elif target.id in self.declared:
            if self.modes.get(target.id) == "mut":
                self._rebinds(target)
            if is_subtype(result, self.declared[target.id]):
                self._bind(target.id, result)
            else:
                self.report("S403", stmt, f"`{target.id}` has type `{show(self.declared[target.id])}` and receives "
                                          f"`{show(result)}`")

    def _rebinds(self, target: ast.Name) -> None:
        self.report("S139", target, f"`{target.id}` is not a list, a dict or a set here, so this rebinds the local name; "
                                    f"the caller keeps the old value")

    # --- loops -----------------------------------------------------------------------------------------

    def _while(self, stmt: ast.While) -> bool:
        head = self.state.forget(self._touched(stmt.body))
        self.state = head
        body = self._loop_specification(stmt)
        self.state = head
        holds, fails = self.condition(stmt.test)
        loop = _Loop()
        self.loops.append(loop)
        self._branch(holds, body)
        self.loops.pop()
        return self._continue(join((fails, *loop.breaks)))

    def _for(self, stmt: ast.For) -> bool:
        elem = self.iterable(stmt.iter)
        head = self.state.forget(self._touched(stmt.body))
        self.state = head
        self.iterated.append(stmt.iter)
        counter = loop_counter(stmt)
        self.unset = frozenset(n.id for n in ast.walk(stmt.target) if isinstance(n, ast.Name)) - {counter}
        with self.block_names({counter: INT} if counter is not None else {}):
            body = self._loop_specification(stmt)
        self.unset = frozenset()
        self.state = head
        loop = _Loop()
        self.loops.append(loop)
        names = self.bind_target(stmt.target, elem)
        with self.block_names(names), self.keys_known(stmt.target, stmt.iter, stmt.body):
            self._branch(self.state, body)
        self.loops.pop()
        self.iterated.pop()
        exits = [s.unbind(names) if s is not None else None for s in loop.breaks]
        return self._continue(join((head, *exits)))

    @contextmanager
    def block_names(self, names: dict[str, Ty]) -> Generator[None]:
        """Names bound by `for`, `except` and `case`: each binding is its own variable, valid in its block."""
        saved = {n: self.declared[n] for n in names if n in self.declared}
        self.declared.update(names)
        self.state = self.state.bind(names)
        try:
            yield
        finally:
            for name in names:
                del self.declared[name]
            self.declared.update(saved)

    # --- exceptions -----------------------------------------------------------------------------------

    def _exception_class(self, expr: ast.expr) -> ExceptionInfo | None:
        if isinstance(expr, ast.Name) and not self.is_variable(expr.id):
            info = self.module.exceptions.get(expr.id)
            if info is not None or expr.id in self.module.unsupported:
                return info
        self.report("S422", expr, f"`{self.text(expr)}` is not an exception class of this module or one of "
                                  f"{', '.join(sorted(RAISABLE))}")
        return None

    def _raise(self, stmt: ast.Raise) -> None:
        if stmt.exc is None:
            if self.handling:
                self.own_exits.again.add((self.handling[-1], self.tries))
            return
        if self.ghost:
            self.report("S424", stmt, "a proof cannot raise")
        call = stmt.exc if isinstance(stmt.exc, ast.Call) else None
        info = self._exception_class(call.func if call is not None else stmt.exc)
        if info is not None:
            self.own_exits.raised.add((info.name, self.tries))
        if info is not None and info.fields is not None:
            shape = call if call is not None else ast.copy_location(ast.Call(stmt.exc, [], []), stmt.exc)
            self.bind_arguments(shape, info.name, info.fields, field_defaults(info.node) if info.node is not None else None)
        elif info is not None and call is not None and self.arguments(call, 0, len(call.args)):
            for arg in call.args:
                if not is_value(ty := self.infer(arg)):
                    self.report("S410", arg, f"an exception holds immutable values, not `{show(ty)}`")
        if stmt.cause is not None and not is_none(stmt.cause):
            if not isinstance(stmt.cause, ast.Name) or not isinstance(self.peek(stmt.cause), Exc):
                self.report("S422", stmt.cause, "the cause must be the exception being handled, or None")

    def _handlers(self, stmt: ast.Try) -> Handlers:
        def named(handler: ast.ExceptHandler) -> frozenset[str]:
            classes = handler.type.elts if isinstance(handler.type, ast.Tuple) else [handler.type]
            return frozenset(e for c in classes if isinstance(c, ast.Name) for e in self.module.raised_as(c.id))

        return Handlers(tuple(map(named, stmt.handlers)))

    def _try(self, stmt: ast.Try) -> bool:
        before = self.state
        breaks = self.loops[-1].breaks if self.loops else []
        earlier = len(breaks)
        # A handler can start after any prefix of the body.
        interrupted = before.forget(self._touched(stmt.body))
        outer = self.tries
        handlers = self._handlers(stmt)
        self.tries = (*outer, handlers)
        exits = [self._branch(before, stmt.body)]
        self.tries = outer
        if stmt.orelse:
            exits = [self._branch(exits[0], stmt.orelse)]
        for i, handler in enumerate(stmt.handlers):
            self.state = interrupted
            assert handler.type is not None
            classes = handler.type.elts if isinstance(handler.type, ast.Tuple) else [handler.type]
            infos = [self._exception_class(c) for c in classes]
            names: dict[str, Ty] = {}
            if handler.name is not None:
                only = infos[0] if len(infos) == 1 else None
                names[handler.name] = Exc(only.name if only is not None else "ValueError")
            self.handling.append((handlers, i))
            with self.block_names(names):
                end = self._branch(self.state, handler.body)
            self.handling.pop()
            exits.append(end.unbind(names) if end is not None else None)
        after = join(exits)
        if stmt.finalbody:
            touched = self._touched([*stmt.body, *stmt.orelse, *(s for h in stmt.handlers for s in h.body)])
            saved, self.in_finally = self.in_finally, True
            end = self._branch(before.forget(touched), stmt.finalbody)
            self.in_finally = saved
            stored = self._touched(stmt.finalbody)
            after = after.through(stored, end) if after is not None and end is not None else None
            # A `break` in the statement also runs the block on its way out.
            breaks[earlier:] = [s.through(stored, end) if s is not None and end is not None else None for s in breaks[earlier:]]
        return self._continue(after)

    # --- match ----------------------------------------------------------------------------------------

    def _match(self, stmt: ast.Match) -> bool:
        subject = self.infer(stmt.subject)
        path = self.path(stmt.subject)
        before = self.state
        rows: list[tuple[Pattern, ...]] = []
        remaining = subject
        exits: list[State | None] = []
        for case in stmt.cases:
            self.state = before
            names: dict[str, Ty] = {}
            pattern = self.pattern(case.pattern, subject, names)
            matched = union(m for m in members(remaining) if _may_match(pattern, m, subject))
            entry = before
            if path is not None and not isinstance(subject, Unknown):
                entry = before.narrow(path, matched)
            self.state = entry
            with self.block_names(names):
                holds: State | None = self.state
                if case.guard is not None:
                    holds, _ = self.condition(case.guard)
                end = self._branch(holds, case.body)
            exits.append(end.unbind(names) if end is not None else None)
            if case.guard is None:
                rows.append((pattern,))
                covered = [m for m in members(remaining) if self._covers(rows, m, subject)]
                remaining = without(remaining, covered)
        if not isinstance(subject, Unknown):
            example = missing(rows, (subject,), self._field_types)
            if example is not None:
                self.report("S420", stmt.subject, f"no case matches `{example[0]}`; add the case, or `case _:`")
        return self._continue(join(exits))

    def _field_types(self, record: str) -> tuple[Ty, ...]:
        return tuple(f.ty for f in self.module.records[record].fields)

    def _covers(self, rows: Sequence[tuple[Pattern, ...]], member: Ty, subject: Ty) -> bool:
        """Whether the rows match every value of one member of the subject's type."""
        if not isinstance(subject, Union):
            return missing(rows, (member,), self._field_types) is None
        inner: list[tuple[Pattern, ...]] = []
        for (pattern,) in rows:
            options = pattern.options if isinstance(pattern, Either) else (pattern,)
            inner += [(p.parts[0] if isinstance(p, Built) else p,) for p in options
                      if not isinstance(p, Built) or p.key == member_key(member)]
        return missing(inner, (member,), self._field_types) is None

    def pattern(self, node: ast.pattern, ty: Ty, names: dict[str, Ty]) -> Pattern:
        """Check a pattern against the type of its subject, and add the names it binds."""
        match node:
            case ast.MatchAs(pattern=None, name=None):
                return WILD
            case ast.MatchAs(pattern=inner, name=name):
                result = WILD if inner is None else self.pattern(inner, ty, names)
                if name is not None:
                    self._capture(node, name, union(m for m in members(ty) if _may_match(result, m, ty)), names)
                return result
            case ast.MatchOr(patterns=options):
                bound: dict[str, Ty] = {}
                classes = [p.cls for p in options if isinstance(p, ast.MatchClass)]
                if is_family(classes):
                    possible = [p for p, c in zip(options, classes, strict=False) if self.class_name(c) in {runtime_class(m) for m in members(ty)}]
                    options = possible or options
                either = Either(tuple(self.pattern(p, ty, bound) for p in options))
                if bound:
                    self.report("S410", node, "alternatives of a pattern cannot bind names")
                return either
            case _:
                pass
        if isinstance(ty, Unknown):
            return self._unknown_subject(node, names)
        if isinstance(ty, Union):
            member = self._pattern_member(node, ty)
            if member is None:
                self._mismatch(node, ty)
                return self._unknown_subject(node, names)
            if isinstance(member, Unknown):
                return self._unknown_subject(node, names)
            return Built(member_key(member), (self.pattern(node, member, names),))
        match node:
            case ast.MatchSingleton(value=value):
                if ty == (NONE if value is None else BOOL):
                    return Built(("literal", value), ())
            case ast.MatchValue(value=value):
                option = self.enum_member(value)
                if isinstance(option, Unknown):
                    return WILD
                if isinstance(option, Member) and isinstance(ty, Choice) and ty.name == option.choice:
                    return Built(option_key(ty, option.name), ())
                literal = int_literal(value)
                if literal is not None and plain(ty) == INT:
                    return Built(("literal", literal), ())
                if isinstance(value, ast.Constant) and isinstance(value.value, str) and plain(ty) == STR:
                    return Built(("literal", value.value), ())
            case ast.MatchSequence(patterns=parts):
                if isinstance(ty, TupleFix) and len(ty.items) == len(parts):
                    inner_patterns = tuple(self.pattern(p, t, names) for p, t in zip(parts, ty.items, strict=True))
                    return Built(("tuple", len(parts)), inner_patterns)
                if isinstance(ty, (ListOf, DequeOf, TupleOf)):
                    self.report("S410", node, f"`{show(ty)}` has no fixed length to match; test `len(...)` and use "
                                              f"indices")
                    return self._unknown_subject(node, names)
            case ast.MatchClass():
                if self.class_name(node.cls) == runtime_class(ty):
                    return self._class_pattern(node, ty, names)
            case _:
                pass
        self._mismatch(node, ty)
        return self._unknown_subject(node, names)

    def _capture(self, node: ast.MatchAs, name: str, ty: Ty, names: dict[str, Ty]) -> None:
        if name in names:
            self.report("S403", node, f"`{name}` is bound twice by one pattern")
        names[name] = ty
        self.capture_types[node] = ty

    def _mismatch(self, node: ast.pattern, ty: Ty) -> None:
        self.report("S410", node, f"the pattern `{ast.unparse(node)}` can never match a value of type `{show(ty)}`")

    def _unknown_subject(self, node: ast.pattern, names: dict[str, Ty]) -> Pattern:
        for child in ast.walk(node):
            if isinstance(child, ast.MatchAs) and child.name is not None:
                names.setdefault(child.name, UNKNOWN)
        return WILD

    def _pattern_member(self, node: ast.pattern, ty: Union) -> Ty | None:
        """The member of a union that a pattern selects."""
        match node:
            case ast.MatchSingleton(value=value):
                wanted: str | None = "None" if value is None else "bool"
            case ast.MatchValue(value=value):
                named = self.enum_member(value)
                if isinstance(named, Unknown):
                    return UNKNOWN
                wanted = named.choice if named is not None else "int" if int_literal(value) is not None else "str"
            case ast.MatchSequence():
                if any(isinstance(m, (ListOf, DequeOf)) for m in ty.members):
                    self.report("S410", node, "a sequence pattern also matches a `list`; separate the two with "
                                              "`isinstance` first")
                    return UNKNOWN
                wanted = "tuple"
            case ast.MatchClass(cls=cls):
                wanted = self.class_name(cls)
            case _:
                return None
        return next((m for m in ty.members if runtime_class(m) == wanted), None)

    def _class_pattern(self, node: ast.MatchClass, ty: Ty, names: dict[str, Ty]) -> Pattern:
        if not isinstance(ty, Record):
            if (node.patterns or node.kwd_patterns) and not isinstance(plain(ty), (Prim, TupleOf, TupleFix, ListOf, DictOf, SetOf)):
                self.report("S415", node, f"`{show(ty)}` has no parts to match; write `{show(ty)}()`, or `{show(ty)}() as x`")
                return self._unknown_subject(node, names)
            # `case int(x):` binds the whole value.
            if len(node.patterns) > 1 or node.kwd_patterns:
                self.report("S415", node, f"`{show(ty)}` has at most one part to match")
                return self._unknown_subject(node, names)
            return self.pattern(node.patterns[0], ty, names) if node.patterns else WILD
        fields = self.module.records[ty.name].fields
        parts: dict[str, Pattern] = {}
        if node.patterns and self.module.records[ty.name].plain:
            self.report("S415", node, f"`{ty.name}` has an `__init__`, so its fields have no order; name them: `{ty.name}(x=...)`")
        if len(node.patterns) > len(fields):
            self.report("S415", node, f"`{ty.name}` has {len(fields)} fields, not {len(node.patterns)}")
        given = [*zip((f.name for f in fields), node.patterns),
                 *zip(node.kwd_attrs, node.kwd_patterns, strict=True)]
        types = {f.name: f.ty for f in fields}
        for name, part in given:
            if name not in types or name in parts:
                self.report("S415", part, f"`{ty.name}` has no field `{name}`" if name not in types
                            else f"the field `{name}` is matched twice")
                self._unknown_subject(part, names)
                continue
            parts[name] = self.pattern(part, types[name], names)
        return Built(("record", ty.name), tuple(parts.get(f.name, WILD) for f in fields))


def _may_match(pattern: Pattern, member: Ty, subject: Ty) -> bool:
    if isinstance(pattern, Either):
        return any(_may_match(p, member, subject) for p in pattern.options)
    return not isinstance(subject, Union) or not isinstance(pattern, Built) or pattern.key == member_key(member)


def _clauses(block: ast.If) -> Iterator[ast.Call]:
    for stmt in block.body:
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
            yield stmt.value


def components(graph: Mapping[str, set[str]]) -> dict[str, int]:
    """Strongly connected components (Tarjan), as a component number per node."""
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    component: dict[str, int] = {}
    stack: list[str] = []

    def visit(node: str) -> None:
        index[node] = low[node] = len(index)
        stack.append(node)
        for succ in sorted(graph.get(node, ())):
            if succ not in index:
                visit(succ)
                low[node] = min(low[node], low[succ])
            elif succ not in component:
                low[node] = min(low[node], index[succ])
        if low[node] == index[node]:
            while True:
                member = stack.pop()
                component[member] = index[node]
                if member == node:
                    break

    for node in sorted(graph):
        if node not in index:
            visit(node)
    return component
