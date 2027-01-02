"""Syntax-level L0: which Python constructs are in the 2027 edition.

This stage sees only the syntax tree. Rules that need types (truthiness, set iteration, `with` on
user context managers, which calls are procedures) belong to later stages; see `rules.py`.

The checker never imports or executes the module it checks.
"""
from __future__ import annotations

import ast
import sys
import warnings
from collections.abc import Iterator
from importlib import import_module

from sibon.tool.diag import Diagnostic, Edit, Fix
from sibon.tool.source import KNOWN_EDITIONS, SourceFile, Span
from sibon.tool.surface import fixes, formats
from sibon.tool.surface.plain import init_of, problems_of
from sibon.tool.surface.blocks import FunctionNode, contract_block, is_failure, is_spec_block, loop_block, parse_and_check
from sibon.tool.surface.inherit import classes_of
from sibon.tool.surface.names import (
    SIBON_EXPORTS, ALL_CLAUSES, ALLOWED_DECORATORS, AMBIENT, BANNED_IMPORTS, BUILTIN_NAMES, CATCHABLE, COMMON_WORDS, CONTRACT_CLAUSES,
    DYNAMIC, EXCEPTION_OPTIONS, EXCLUDED_TYPES, FIELD_OPTIONS, FLOAT_NAMES, FORMATTING, GENEXP_CONSUMERS,
    IMPORT_WHITELIST, INSTEAD, LAZY_ITERATION, PROOF_STATEMENTS, RAISABLE, RECORD_OPTIONS, SPECIAL_METHODS, SPEC_ONLY_FUNCTIONS, STDLIB, VIEW_FUNCTIONS,
    is_builtin_exception,
)

type BlockKind = str            # "contract" | "loop" | "proof"

_COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
_SCOPES = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)
_OPERATOR_NODES = (ast.operator, ast.cmpop, ast.unaryop, ast.boolop, ast.expr_context)


def check_source(src: SourceFile) -> list[Diagnostic]:
    """All syntax-level diagnostics for one file. The caller has established it is a Sibon file."""
    edition = src.edition
    try:
        tree, problems = parse_and_check(src)
    except SyntaxError as err:
        return [_syntax_error(src, err)]
    if edition not in KNOWN_EDITIONS:
        span = src.span(tree.body[0]) if tree.body else None
        return [Diagnostic("X002", span or Span(src.path, 1, 1, 1, 1),
                           f"edition `{edition}` is not known; this checker knows {', '.join(sorted(KNOWN_EDITIONS))}")]
    checker = SubsetChecker(src, tree)
    for problem in problems:
        checker.report("S140", problem.node, problem.message)
    checker.run()
    if not checker.diags:
        # The compiler reports what the parser does not, such as `break` outside a loop. Nothing is executed.
        try:
            with warnings.catch_warnings(action="ignore"):
                compile(src.text, src.path, "exec", dont_inherit=True)
        except SyntaxError as err:
            return [_syntax_error(src, err)]
    return sorted(checker.diags, key=lambda d: (d.span.line, d.span.col, d.code))


def _syntax_error(src: SourceFile, err: SyntaxError) -> Diagnostic:
    line, col = err.lineno or 1, err.offset or 1
    return Diagnostic("X001", Span(src.path, line, col, line, col), err.msg)


def _before(stmt: ast.AST, parent: ast.AST) -> list[ast.stmt]:
    """The statements before this one in the same block, the nearest first."""
    for field in ("body", "orelse", "finalbody"):
        block: list[ast.stmt] | ast.expr = getattr(parent, field, [])           # the body of a lambda is an expression
        if isinstance(block, list) and (here := [i for i, s in enumerate(block) if s is stmt]):
            return block[:here[0]][::-1]
    return []


def _assigns(stmt: ast.stmt, name: str) -> bool:
    """Whether a statement is an assignment to the variable."""
    targets = stmt.targets if isinstance(stmt, ast.Assign) else [stmt.target] if isinstance(stmt, ast.AnnAssign) and stmt.value is not None else []
    return any(n.id == name and isinstance(n.ctx, ast.Store) for t in targets for n in _names_in_target(t))


def _names_in_target(target: ast.expr) -> Iterator[ast.Name]:
    for node in ast.walk(target):
        if isinstance(node, ast.Name):
            yield node


def _can_be_called(node: ast.AST) -> bool:
    """Whether what a node defines could be called by its name."""
    if isinstance(node, ast.arg):
        head = node.annotation.value if isinstance(node.annotation, ast.Subscript) else node.annotation
        return isinstance(head, ast.Name) and head.id == "Callable"
    return isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) or isinstance(node, ast.alias) and node.asname is not None


def _pattern_names(pattern: ast.pattern) -> Iterator[str]:
    for node in ast.walk(pattern):
        if isinstance(node, ast.MatchAs) and node.name is not None:
            yield node.name
        elif isinstance(node, ast.MatchStar) and node.name is not None:
            yield node.name
        elif isinstance(node, ast.MatchMapping) and node.rest is not None:
            yield node.rest


def _decorator_name(dec: ast.expr) -> str | None:
    target = dec.func if isinstance(dec, ast.Call) else dec
    if isinstance(target, ast.Name):
        return target.id
    if isinstance(target, ast.Attribute):
        return target.attr
    return None


def _call_name(call: ast.Call) -> str | None:
    return call.func.id if isinstance(call.func, ast.Name) else None


def _is_auto(expr: ast.expr) -> bool:
    return isinstance(expr, ast.Call) and _call_name(expr) == "auto" and not expr.args and not expr.keywords


def _is_inert(expr: ast.expr) -> bool:
    """Whether evaluating the expression can neither fail nor change anything."""
    if isinstance(expr, ast.UnaryOp):
        return isinstance(expr.operand, ast.Constant)
    if isinstance(expr, ast.Attribute):
        return _is_inert(expr.value)
    return isinstance(expr, (ast.Constant, ast.Name, ast.Lambda))


def _keyword(call: ast.Call, name: str) -> ast.keyword | None:
    for kw in call.keywords:
        if kw.arg == name:
            return kw
    return None


def _annotations(stmt: ast.stmt) -> Iterator[ast.expr]:
    """Annotations evaluated at import. Local variables and the value of a type alias are skipped."""
    if isinstance(stmt, ast.AnnAssign) and stmt.simple:
        yield stmt.annotation
    elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
        args = stmt.args
        for arg in (*args.posonlyargs, *args.args, *args.kwonlyargs):
            if arg.annotation is not None:
                yield arg.annotation
        if stmt.returns is not None:
            yield stmt.returns
    elif isinstance(stmt, ast.ClassDef):
        for part in stmt.body:
            yield from _annotations(part)


def _outside_lambdas(expr: ast.AST) -> Iterator[ast.AST]:
    yield expr
    if not isinstance(expr, ast.Lambda):
        for child in ast.iter_child_nodes(expr):
            yield from _outside_lambdas(child)


class SubsetChecker:
    def __init__(self, src: SourceFile, tree: ast.Module) -> None:
        self.src = src
        self.tree = tree
        self.diags: list[Diagnostic] = []
        self.parent: dict[ast.AST, ast.AST] = {}
        for node in ast.walk(tree):
            for child in ast.iter_child_nodes(node):
                self.parent[child] = node
        self.module_names: dict[str, ast.stmt] = {}
        self.classes, self.class_problems = classes_of(tree)
        self.module_imports: dict[str, str] = {}         # local name -> module, for `import m as n`
        self.async_functions: set[str] = set()
        self.enum_members: dict[str, list[str]] = {}     # member name -> enum classes that define it
        self.trusted: set[ast.AST] = set()
        self.words = SPEC_ONLY_FUNCTIONS - COMMON_WORDS | {a.name for s in tree.body if isinstance(s, ast.ImportFrom) and s.module == "sibon"
                                                           for a in s.names if a.name in COMMON_WORDS}
        self._collect_module()

    # --- infrastructure ---------------------------------------------------------------------------

    def report(self, code: str, node: ast.AST, message: str, fix: Fix | None = None) -> None:
        if fix is not None:
            try:
                fixed = fixes.apply_edits(self.src.text, fix.edits)
            except ValueError:
                fix = None
            else:
                if not fixes.parses(fixed):
                    fix = None
        self.diags.append(Diagnostic(code, self.src.span(node), message, fix))

    def ancestors(self, node: ast.AST) -> Iterator[ast.AST]:
        current = self.parent.get(node)
        while current is not None:
            yield current
            current = self.parent.get(current)

    def enclosing_function(self, node: ast.AST) -> FunctionNode | None:
        for anc in self.ancestors(node):
            if isinstance(anc, (ast.FunctionDef, ast.AsyncFunctionDef)):
                return anc
        return None

    def is_within(self, node: ast.AST, container: ast.AST) -> bool:
        return node is container or any(anc is container for anc in self.ancestors(node))

    def spec_block(self, node: ast.AST) -> tuple[ast.If, BlockKind] | None:
        """The innermost `if SPEC:` block whose body contains `node`, and its kind."""
        child: ast.AST = node
        for anc in self.ancestors(node):
            if isinstance(anc, ast.stmt) and is_spec_block(anc) and any(child is s for s in anc.body):
                return anc, self.block_kind(anc)
            if isinstance(anc, _SCOPES) and not isinstance(anc, ast.Lambda):
                return None
            child = anc
        return None

    def block_kind(self, block: ast.If) -> BlockKind:
        parent = self.parent.get(block)
        if isinstance(parent, (ast.FunctionDef, ast.AsyncFunctionDef)) and contract_block(parent) is block:
            return "contract"
        if isinstance(parent, (ast.For, ast.While)) and loop_block(parent) is block:
            return "loop"
        return "proof"

    def in_ghost_function(self, node: ast.AST) -> bool:
        fn = self.enclosing_function(node)
        return fn is not None and any(_decorator_name(d) in ("ghost", "lemma") for d in fn.decorator_list)

    def in_invariant(self, node: ast.AST) -> bool:
        fn = self.enclosing_function(node)
        return fn is not None and any(_decorator_name(d) == "invariant" for d in fn.decorator_list)

    def in_spec(self, node: ast.AST) -> bool:
        return self.spec_block(node) is not None or self.in_ghost_function(node) or self.in_invariant(node)

    def locally_bound(self, node: ast.Name) -> bool:
        """Is this name bound by an enclosing comprehension or lambda (a scope of its own)?"""
        for anc in self.ancestors(node):
            if isinstance(anc, _COMPREHENSIONS):
                for gen in anc.generators:
                    if any(n.id == node.id for n in _names_in_target(gen.target)):
                        return True
            elif isinstance(anc, ast.Lambda):
                args = anc.args
                if any(a.arg == node.id for a in args.posonlyargs + args.args + args.kwonlyargs):
                    return True
            elif isinstance(anc, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                return False
        return False

    # --- module-level collection ------------------------------------------------------------------

    def _collect_module(self) -> None:
        for stmt in self.tree.body:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                self.module_names[stmt.name] = stmt
                if isinstance(stmt, ast.AsyncFunctionDef):
                    self.async_functions.add(stmt.name)
                if any(_decorator_name(d) == "trusted" for d in stmt.decorator_list):
                    self.trusted.add(stmt)
            elif isinstance(stmt, ast.ClassDef):
                self.module_names[stmt.name] = stmt
                bases = {b.id for b in stmt.bases if isinstance(b, ast.Name)}
                if "Enum" in bases:
                    for item in stmt.body:
                        if isinstance(item, ast.Assign):
                            for target in item.targets:
                                if isinstance(target, ast.Name):
                                    self.enum_members.setdefault(target.id, []).append(stmt.name)
            elif isinstance(stmt, ast.Assign):
                for target in stmt.targets:
                    self.module_names.update((n.id, stmt) for n in _names_in_target(target))
            elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                self.module_names[stmt.target.id] = stmt
            elif isinstance(stmt, ast.TypeAlias):
                self.module_names[stmt.name.id] = stmt
            elif isinstance(stmt, ast.Import):
                for alias in stmt.names:
                    local = alias.asname or alias.name.split(".")[0]
                    self.module_names[local] = stmt
                    self.module_imports[local] = alias.name if alias.asname else alias.name.split(".")[0]
            elif isinstance(stmt, ast.ImportFrom):
                for alias in stmt.names:
                    self.module_names[alias.asname or alias.name] = stmt

    def in_trusted(self, node: ast.AST) -> bool:
        for anc in self.ancestors(node):
            if anc in self.trusted:
                fn = anc
                assert isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef))
                return any(self.is_within(node, s) for s in fn.body if not self._is_contract(s))
        return False

    # --- driver -----------------------------------------------------------------------------------

    def run(self) -> None:
        self.check_module_structure()
        for node, message in self.class_problems:
            self.report("D304", node, message)
        if sys.version_info < (3, 14):
            self.check_annotation_order()
        for node in ast.walk(self.tree):
            if self.in_trusted(node):
                continue
            method = getattr(self, f"visit_{type(node).__name__}", None)
            if method is not None:
                method(node)
        for node in ast.walk(self.tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if node in self.trusted:
                    self._check_trusted_body(node)
                else:
                    self.check_function_scope(node)
        self.check_shadowing()

    def _is_contract(self, stmt: ast.stmt) -> bool:
        return is_spec_block(stmt) and self.block_kind(stmt) == "contract"

    def _check_trusted_body(self, fn: FunctionNode) -> None:
        """The body is not checked, except that a contract in the wrong place would be ignored."""
        for node in ast.walk(fn):
            if isinstance(node, ast.stmt) and is_spec_block(node) and not self._is_contract(node):
                self.report("S123", node, "the contract of a `@trusted` function is its first statement")

    # --- 4.1 module structure ---------------------------------------------------------------------

    def _new_types(self) -> set[str]:
        return {t.id for s in self.tree.body if isinstance(s, ast.Assign) and isinstance(s.value, ast.Call) and _call_name(s.value) == "NewType"
                for t in s.targets if isinstance(t, ast.Name)}

    def _is_constant_table(self, expr: ast.expr) -> bool:
        """A list or a dictionary that nothing changes, because its type is a read-only one."""
        parts = expr.elts if isinstance(expr, ast.List) else [*expr.keys, *expr.values] if isinstance(expr, ast.Dict) else [None]
        return all(p is not None and self._is_constant_expr(p) for p in parts)

    def _is_constant_expr(self, expr: ast.expr) -> bool:
        if isinstance(expr, ast.Constant):
            return True
        if isinstance(expr, ast.Tuple):
            return all(self._is_constant_expr(e) for e in expr.elts)
        if isinstance(expr, ast.UnaryOp):
            return self._is_constant_expr(expr.operand)
        if isinstance(expr, ast.BinOp):
            return self._is_constant_expr(expr.left) and self._is_constant_expr(expr.right)
        if isinstance(expr, (ast.Name, ast.Attribute)):
            return True
        if isinstance(expr, ast.Call) and _call_name(expr) == "NewType":
            return True
        if isinstance(expr, ast.Call) and _call_name(expr) in self._new_types():
            return all(map(self._is_constant_expr, expr.args)) and not expr.keywords
        if isinstance(expr, ast.Call) and _call_name(expr) in ("frozenset", "frozendict", "tuple"):
            return all(
                self._is_constant_expr(a) or (isinstance(a, (ast.List, ast.Set, ast.Dict))
                                              and all(self._is_constant_expr(e) for e in ast.iter_child_nodes(a)
                                                      if isinstance(e, ast.expr)))
                for a in expr.args
            ) and not expr.keywords
        return False

    def check_annotation_order(self) -> None:
        """Before 3.14 Python evaluates annotations while defining the function or class."""
        if any(isinstance(s, ast.ImportFrom) and s.module == "__future__" and not s.level for s in self.tree.body):
            return
        pending = set(self.tree.body)
        for stmt, written in zip(self.tree.body, ast.parse(self.src.text).body, strict=True):      # quotes put it off
            if isinstance(stmt, ast.AnnAssign):
                pending.remove(stmt)          # Python assigns the value before evaluating the annotation
            names = (n for expr in _annotations(written) for n in ast.walk(expr) if isinstance(n, ast.Name))
            for node in names:
                if self.module_names.get(node.id) in pending:
                    edits = fixes.ensure_import(self.src, self.tree, "__future__", "annotations")
                    self.report("S408", node, f"`{node.id}` has no value yet when Python evaluates this annotation",
                                Fix("add `from __future__ import annotations`", tuple(edits)))
                    return
            pending.discard(stmt)

    def check_module_structure(self) -> None:
        for index, stmt in enumerate(self.tree.body):
            if isinstance(stmt, (ast.Import, ast.ImportFrom, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef,
                                 ast.TypeAlias)):
                continue
            if index == 0 and isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) \
                    and isinstance(stmt.value.value, str):
                continue
            if isinstance(stmt, (ast.Assign, ast.AnnAssign)):
                targets = stmt.targets if isinstance(stmt, ast.Assign) else [stmt.target]
                value = stmt.value
                if value is None:
                    self.report("S101", stmt, "a top-level declaration needs a value")
                    continue
                if len(targets) == 1 and isinstance(targets[0], ast.Name) and (self._is_constant_expr(value) or self._is_constant_table(value)):
                    continue
                if isinstance(value, ast.Set):
                    self.report("S101", stmt, "a set of the module can be changed; write `frozenset({...})`")
                    continue
                if isinstance(value, (ast.List, ast.Dict, ast.ListComp, ast.DictComp, ast.SetComp)):
                    self.report("S101", stmt, "a list or dictionary of the module can only have constants in it; pass state as a "
                                              "`Mut` parameter or keep it in an object")
                    continue
                self.report("S101", stmt, "top-level assignment must bind one name to an immutable constant")
                continue
            self.report("S101", stmt, f"`{type(stmt).__name__}` at module top level runs code at import")

    def _check_module_name(self, module: str, node: ast.AST) -> bool:
        if module in IMPORT_WHITELIST or module == "sibon" or module.startswith("sibon."):
            if module.startswith("sibon.") and module not in SIBON_EXPORTS:
                self.report("S102", node, f"`{module}` is not part of the sibon vocabulary; "
                                          f"it has {', '.join(sorted(SIBON_EXPORTS))}")
                return False
            return True
        if module.split(".")[0] in STDLIB or module.split(".")[0] == "__future__":
            hint = " (asyncio: use sibon.aio)" if module.split(".")[0] == "asyncio" else ""
            self.report("S102", node, f"`{module}` is not importable from Sibon code{hint}")
            return False
        return True                  # another Sibon module or a registered boundary module

    def visit_Import(self, node: ast.Import) -> None:
        if not isinstance(self.parent.get(node), ast.Module):
            self.report("S103", node, "imports must be at module top level")
        if getattr(node, "is_lazy", False):
            self.report("S103", node, "a lazy import runs at the first use of a name; import at once")
        for alias in node.names:
            if self._check_module_name(alias.name, node) and (alias.name == "sibon" or alias.name.startswith("sibon.")):
                self.report("S104", node, f"import names from {alias.name} with `from {alias.name} import ...`")

    def visit_ImportFrom(self, node: ast.ImportFrom) -> None:
        if not isinstance(self.parent.get(node), ast.Module):
            self.report("S103", node, "imports must be at module top level")
        if getattr(node, "is_lazy", False):
            self.report("S103", node, "a lazy import runs at the first use of a name; import at once")
        module = node.module or ""
        if any(alias.name == "*" for alias in node.names):
            self.report("S103", node, "`import *` hides where names come from")
            return
        if node.level > 0:
            return
        if module == "__future__" and all(a.name == "annotations" for a in node.names):
            if any(a.asname is not None for a in node.names):
                self.report("S104", node, "import `annotations` under its own name")
            return
        if not self._check_module_name(module, node):
            return
        banned = BANNED_IMPORTS.get(module, frozenset())
        exports = SIBON_EXPORTS.get(module)
        for alias in node.names:
            if alias.name in banned:
                advice = f"; use {INSTEAD[alias.name]}" if alias.name in INSTEAD else ""
                self.report("S104", node, f"`{module}.{alias.name}` is not available in Sibon{advice}")
            elif exports is not None and alias.name not in exports:
                self.report("S104", node, f"`{module}` does not export `{alias.name}`")
            elif module in IMPORT_WHITELIST and module != "sibon" and not hasattr(import_module(module), alias.name):
                self.report("S104", node, f"`{module}` has no `{alias.name}`")
            elif (module == "sibon" or module.startswith("sibon.")) and alias.asname is not None:
                self.report("S104", node, f"import `{alias.name}` under its own name; the checker recognises "
                                          f"the sibon vocabulary by name")

    # --- names and attributes ---------------------------------------------------------------------

    def visit_Name(self, node: ast.Name) -> None:
        name = node.id
        if name.startswith("__"):
            self.report("S106", node, f"`{name}`: names starting with `__` cannot appear")
            return
        parent = self.parent.get(node)
        if name == "SPEC":
            if isinstance(node.ctx, ast.Load) and isinstance(parent, ast.If) and parent.test is node:
                if parent.orelse:
                    self.report("S108", parent, "`if SPEC:` cannot have an `else` or `elif`")
                return
            self.report("S108", node, "`SPEC` may only appear as the whole condition of `if SPEC:`")
            return
        if not isinstance(node.ctx, ast.Load) or name in self.module_names or self.locally_bound(node):
            return
        is_called = isinstance(parent, ast.Call) and parent.func is node
        if name in DYNAMIC or (name == "type" and is_called):
            self.report("S105", node, f"`{name}` is a dynamic feature")
        elif name in AMBIENT:
            fix = None
            if name == "print" and is_called and isinstance(parent, ast.Call) and not parent.keywords:
                start, end = self.src.node_range(node)
                edits = [Edit(start, end, "trace"), *fixes.ensure_import(self.src, self.tree, "sibon", "trace")]
                fix = Fix("replace print with sibon.trace", tuple(edits))
            self.report("S107", node, f"`{name}` needs ambient authority", fix)
        elif name in LAZY_ITERATION:
            self.report("D303", node, f"`{name}` is a lazy iterator")
        elif name in FORMATTING:
            self.report("S122", node, f"`{name}` output depends on the CPython version")
        elif name in FLOAT_NAMES:
            self.report("D307", node, f"`{name}` is not in the 2027 edition")
        elif name in EXCLUDED_TYPES:
            self.report("S128", node, f"`{name}` is not in the 2027 edition")
        elif name == "super":
            self.report("D304", node, "`super()` is not in the 2027 edition; put the shared part into a method with a name of its own")
        elif name == "TYPE_CHECKING":
            self.report("S104", node, "`TYPE_CHECKING` is another static/runtime switch; only SPEC exists")

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if node.attr.startswith("__"):
            self.report("S106", node, f"`{node.attr}`: names starting with `__` cannot appear")
            return
        value = node.value
        if isinstance(value, ast.Name) and self.module_imports.get(value.id) == "asyncio":
            fix = None
            parent = self.parent.get(node)
            if node.attr == "gather" and isinstance(parent, ast.Call) and parent.func is node and not parent.keywords:
                start, end = self.src.node_range(node)
                edits = [Edit(start, end, "gather"), *fixes.ensure_import(self.src, self.tree, "sibon.aio", "gather")]
                fix = Fix("use sibon.aio.gather", tuple(edits))
            self.report("S132", node, f"`asyncio.{node.attr}` is not part of structured async", fix)
        elif isinstance(value, ast.Name) and self.module_imports.get(value.id) == "typing" \
                and node.attr in BANNED_IMPORTS["typing"]:
            self.report("S104", node, f"`typing.{node.attr}` is not available in Sibon")
        elif node.attr == "format" and isinstance(value, (ast.Constant, ast.JoinedStr)):
            self.report("S122", node, "`str.format` reads attributes and items of its arguments")

    # --- statements -------------------------------------------------------------------------------

    def visit_Global(self, node: ast.Global) -> None:
        self.report("S110", node, "`global` makes shared mutable state")

    def visit_Nonlocal(self, node: ast.Nonlocal) -> None:
        self.report("S110", node, "`nonlocal` makes shared mutable state")

    def visit_Delete(self, node: ast.Delete) -> None:
        for target in node.targets:
            if not isinstance(target, ast.Subscript):
                self.report("S110", target, "`del` breaks definite assignment")

    def visit_Assign(self, node: ast.Assign) -> None:
        if len(node.targets) > 1:
            self.report("C204", node, "chained assignment binds several names to one object")

    def visit_AugAssign(self, node: ast.AugAssign) -> None:
        if isinstance(node.op, ast.Div):
            self.report("D307", node, "`/=` produces a float; use `//=`")

    def visit_NamedExpr(self, node: ast.NamedExpr) -> None:
        self.report("C207", node, "`:=` assigns inside an expression")

    def visit_For(self, node: ast.For) -> None:
        if node.orelse:
            self.report("C203", node, "`for ... else` runs the else block when the loop did not break")

    def visit_While(self, node: ast.While) -> None:
        if node.orelse:
            self.report("C203", node, "`while ... else` runs the else block when the loop did not break")

    def visit_AsyncFor(self, node: ast.AsyncFor) -> None:
        self.report("D306", node, "`async for` is not in the 2027 edition")

    def visit_comprehension(self, node: ast.comprehension) -> None:
        if node.is_async:
            self.report("D306", node.target, "async comprehensions are not in the 2027 edition")

    def visit_Yield(self, node: ast.Yield) -> None:
        self.report("D301", node, "generators are not in the 2027 edition")

    def visit_YieldFrom(self, node: ast.YieldFrom) -> None:
        self.report("D301", node, "generators are not in the 2027 edition")

    def visit_TryStar(self, node: ast.TryStar) -> None:
        self.report("S119", node, "`except*` handlers receive an exception group, not the exception")
        self._check_try(node.handlers, node.finalbody)

    def visit_Try(self, node: ast.Try) -> None:
        self._check_try(node.handlers, node.finalbody)

    def _check_try(self, handlers: list[ast.ExceptHandler], finalbody: list[ast.stmt]) -> None:
        for handler in handlers:
            self._check_handler(handler)
        for stmt in finalbody:
            self._check_finally(stmt, in_loop=False)

    def _check_handler(self, handler: ast.ExceptHandler) -> None:
        if handler.type is None:
            self.report("S117", handler, "bare `except:` catches aborts such as MemoryError and RecursionError")
            return
        types = handler.type.elts if isinstance(handler.type, ast.Tuple) else [handler.type]
        for t in types:
            name = t.id if isinstance(t, ast.Name) else t.attr if isinstance(t, ast.Attribute) else None
            if name is None:
                continue
            if name == "RuntimeError":
                self.report("S117", t, "`except RuntimeError` catches RecursionError too; raise and catch a class of your own")
            elif name == "CancelledError" or (is_builtin_exception(name) and name not in CATCHABLE):
                self.report("S117", t, f"`except {name}` catches more than the modelled exceptions")

    def _check_finally(self, node: ast.AST, in_loop: bool) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)):
            return
        if isinstance(node, (ast.Return, ast.Raise)):
            self.report("S120", node, f"`{type(node).__name__.lower()}` in `finally` replaces the exception in flight")
        elif isinstance(node, (ast.Break, ast.Continue)) and not in_loop:
            self.report("S120", node, f"`{type(node).__name__.lower()}` in `finally` discards the exception in flight")
        elif isinstance(node, ast.Await):
            self.report("S120", node, "`await` in `finally` can be cancelled while an exception is in flight")
        loop = in_loop or isinstance(node, (ast.For, ast.While))
        for child in ast.iter_child_nodes(node):
            self._check_finally(child, loop)

    def visit_Raise(self, node: ast.Raise) -> None:
        if node.exc is None:
            for anc in self.ancestors(node):
                if isinstance(anc, ast.ExceptHandler):
                    return
                if isinstance(anc, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    break
            self.report("S121", node, "bare `raise` re-raises the exception being handled; there is none here")
            return
        exc = node.exc.func if isinstance(node.exc, ast.Call) else node.exc
        name = exc.id if isinstance(exc, ast.Name) else None
        if name is None or not is_builtin_exception(name) or name in RAISABLE or is_failure(node):
            return
        extra = " (StopIteration becomes RuntimeError when it leaves a coroutine or generator)" \
            if name in ("StopIteration", "StopAsyncIteration", "GeneratorExit") else ""
        self.report("S118", node, f"`{name}` may not be raised by Sibon code{extra}")

    def visit_If(self, node: ast.If) -> None:
        if is_spec_block(node) and self.block_kind(node) == "proof":
            for stmt in node.body:
                self._check_proof_statement(stmt)

    def _check_proof_statement(self, stmt: ast.stmt) -> None:
        if isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Assert, ast.Pass)):
            return
        if isinstance(stmt, ast.Expr):
            if any(isinstance(n, ast.Await) for n in ast.walk(stmt)):
                self.report("S124", stmt, "ghost code cannot await")
            return
        if isinstance(stmt, (ast.If, ast.For)):
            for child in stmt.body + stmt.orelse:
                self._check_proof_statement(child)
            return
        if isinstance(stmt, ast.Match):
            for case in stmt.cases:
                for child in case.body:
                    self._check_proof_statement(child)
            return
        self.report("S124", stmt, f"`{type(stmt).__name__}` cannot appear in a proof block")

    def visit_Match(self, node: ast.Match) -> None:
        for case in node.cases:
            for pattern in ast.walk(case.pattern):
                if isinstance(pattern, ast.MatchAs) and pattern.pattern is None and pattern.name is not None \
                        and pattern.name in self.module_names:
                    owners = self.enum_members.get(pattern.name, [])
                    fix = None
                    if len(owners) == 1:
                        start, end = self.src.node_range(pattern)
                        fix = Fix(f"compare with {owners[0]}.{pattern.name}",
                                  (Edit(start, end, f"{owners[0]}.{pattern.name}"),))
                    self.report("S127", pattern, f"`case {pattern.name}:` binds a new name `{pattern.name}`; "
                                                 f"it does not compare with the existing one", fix)

    # --- definitions ------------------------------------------------------------------------------

    def _check_decorators(self, node: FunctionNode | ast.ClassDef) -> None:
        for dec in node.decorator_list:
            name = _decorator_name(dec)
            if name == "implements":
                if not (isinstance(node, ast.ClassDef) and isinstance(dec, ast.Call) and len(dec.args) == 1 and isinstance(dec.args[0], ast.Name)
                        and not dec.keywords):
                    self.report("S138", dec, "`@implements(Model)` stands above a class and names another class")
            elif name in ALLOWED_DECORATORS and (name == "dataclass") != isinstance(node, ast.ClassDef):
                self.report("S138", dec, f"`@{name}` is for {'functions and methods' if name != 'dataclass' else 'classes'}")
            elif name in ALLOWED_DECORATORS and name != "dataclass" and isinstance(dec, ast.Call):
                self.report("S138", dec, f"write `@{name}` without parentheses")
            elif name not in ALLOWED_DECORATORS:
                self.report("S138", dec, f"decorator `{name or ast.unparse(dec)}` is not in the subset")

    def _check_definition_place(self, node: FunctionNode | ast.ClassDef) -> None:
        parent = self.parent.get(node)
        if isinstance(parent, ast.Module):
            return
        if isinstance(parent, ast.ClassDef) and isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            return
        kind = "class" if isinstance(node, ast.ClassDef) else "function"
        self.report("D302", node, f"nested {kind} definition `{node.name}`")

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self._visit_function(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        self._visit_function(node)

    def _visit_function(self, node: FunctionNode) -> None:
        owner = self.parent.get(node)
        special = isinstance(owner, ast.ClassDef) and (node.name in SPECIAL_METHODS or node is init_of(owner))
        if node.name == "__init__" and isinstance(owner, ast.ClassDef) and not special:
            self.report("S106", node, "a data class or a class with a base has no `__init__` of its own")
        elif node.name.startswith("__") and not special:
            self.report("S106", node, f"`{node.name}`: a class can define only {', '.join(sorted(SPECIAL_METHODS))}")
        self._check_definition_place(node)
        self._check_decorators(node)

    def visit_arguments(self, node: ast.arguments) -> None:
        if node.vararg is not None:
            self.report("D308", node.vararg, f"`*{node.vararg.arg}` is not in the 2027 edition")
        if node.kwarg is not None:
            self.report("D308", node.kwarg, f"`**{node.kwarg.arg}` is not in the 2027 edition")
        positional = node.posonlyargs + node.args
        pairs = list(zip(positional[len(positional) - len(node.defaults):], node.defaults, strict=True))
        pairs += [(a, d) for a, d in zip(node.kwonlyargs, node.kw_defaults, strict=True) if d is not None]
        for arg, default in pairs:
            for name_node in [arg]:
                if name_node.arg.startswith("__"):
                    self.report("S106", name_node, f"`{name_node.arg}`: names starting with `__` cannot appear")
            if not self._is_constant_expr(default):
                fix = None
                ann = arg.annotation
                if isinstance(default, ast.List) and not default.elts and isinstance(ann, ast.Subscript) \
                        and isinstance(ann.value, ast.Name) and ann.value.id in ("Sequence", "tuple"):
                    start, end = self.src.node_range(default)
                    fix = Fix("use an empty tuple", (Edit(start, end, "()"),))
                self.report("S113", default, f"the default of `{arg.arg}` is evaluated once and shared by all calls, so "
                                                    f"it must be an immutable constant", fix)

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        self._check_definition_place(node)
        self._check_decorators(node)
        if node.keywords:
            self.report("S129", node, "class keywords such as `metaclass=` are not in the subset")
        bases = [b.id if isinstance(b, ast.Name) else b.attr if isinstance(b, ast.Attribute) else "?" for b in node.bases]
        dataclass_dec = next((d for d in node.decorator_list if _decorator_name(d) == "dataclass"), None)
        options: dict[str, ast.expr] = {}
        if isinstance(dataclass_dec, ast.Call):
            options = {kw.arg: kw.value for kw in dataclass_dec.keywords if kw.arg is not None}

        def flag(name: str) -> bool:
            value = options.get(name)
            return isinstance(value, ast.Constant) and value.value is True

        if bases == []:
            if init_of(node) is not None:
                for place, message in problems_of(node):
                    self.report("S129", place, message)
            elif dataclass_dec is None:
                self.report("S129", node, f"`{node.name}` has no `__init__`; use `@dataclass` or `@dataclass(frozen=True)`")
            self._check_dataclass_options(dataclass_dec, RECORD_OPTIONS)
            self._check_class_body(node, enum=False)
        elif len(bases) == 1 and self._is_exception(node, bases[0]):
            if dataclass_dec is not None and flag("frozen"):
                self.report("S129", dataclass_dec, "an exception cannot be frozen: raising it writes __traceback__")
            if dataclass_dec is None and any(isinstance(s, (ast.AnnAssign, ast.Assign)) for s in node.body):
                self.report("S129", node, "exception fields need @dataclass(eq=False)")
            if dataclass_dec is not None:
                eq = options.get("eq")
                if not (isinstance(eq, ast.Constant) and eq.value is False):
                    self.report("S129", dataclass_dec, "an exception with fields is written @dataclass(eq=False); "
                                                       "a generated __eq__ makes it unhashable")
                self._check_dataclass_options(dataclass_dec, EXCEPTION_OPTIONS | {"frozen"})
            self._check_class_body(node, enum=False)
        elif bases == ["Enum"]:
            self._check_class_body(node, enum=True)
        elif bases == ["ABC"] or node.name in self.classes:
            self._check_dataclass_options(dataclass_dec, RECORD_OPTIONS)
            self._check_class_body(node, enum=False)
        elif bases in (["Protocol"], ["Capability", "Protocol"]):
            self._check_class_body(node, enum=False)
        else:
            for base, name in zip(node.bases, bases, strict=True):
                if name in ("Exception", "Enum", "Protocol", "Capability", "Generic"):
                    continue
                if name in EXCLUDED_TYPES:
                    continue              # reported by visit_Name as S128
                self.report("D304", base, f"inheritance from `{name}`; a class has one base: a data class or an abstract class of its module, or an exception class")

    def _is_exception(self, node: ast.ClassDef, name: str) -> bool:
        """Whether the base of `node` is an exception class. For one of another module, a later stage knows."""
        found = self.module_names.get(name)
        if found is None:
            return name == "Exception" or name in RAISABLE
        if isinstance(found, ast.ClassDef):
            return found.lineno < node.lineno and len(found.bases) == 1 and isinstance(found.bases[0], ast.Name) and self._is_exception(found, found.bases[0].id)
        data = next((d for d in node.decorator_list if _decorator_name(d) == "dataclass"), None)
        return isinstance(found, ast.ImportFrom) and found.module not in IMPORT_WHITELIST \
            and (data is None or isinstance(data, ast.Call) and any(k.arg == "eq" for k in data.keywords))

    def _check_dataclass_options(self, dec: ast.expr | None, allowed: frozenset[str]) -> None:
        if not isinstance(dec, ast.Call):
            return
        for kw in dec.keywords:
            if kw.arg is not None and kw.arg not in allowed:
                self.report("S129", kw.value, f"dataclass option `{kw.arg}` is not in the subset: construction and "
                                              f"equality must involve every field")
            elif kw.arg is not None and not (isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, bool)):
                self.report("S129", kw.value, f"`{kw.arg}=` takes `True` or `False`")
        for arg in dec.args:
            self.report("S129", arg, "dataclass options are given by keyword")

    def _check_class_names(self, node: ast.ClassDef) -> None:
        """Python looks up the names in a class body, but not those in its methods, among the names of the class first."""
        lazy = any(isinstance(s, ast.ImportFrom) and s.module == "__future__" for s in self.tree.body)
        bound: set[str] = set()
        for stmt in node.body:
            parts: list[ast.expr] = [] if lazy else [*_annotations(stmt)]
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                parts += [*stmt.decorator_list, *stmt.args.defaults, *(d for d in stmt.args.kw_defaults if d is not None)]
            elif isinstance(stmt, ast.Assign):
                parts.append(stmt.value)
            for name in (n for part in parts for n in _outside_lambdas(part) if isinstance(n, ast.Name) and n.id in bound):
                self.report("S403", name, f"in the body of `{node.name}`, `{name.id}` means the member of the class; rename one of them")
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                bound.add(stmt.name)
            elif isinstance(stmt, ast.Assign) or isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
                targets = stmt.targets if isinstance(stmt, ast.Assign) else [stmt.target]
                bound |= {t.id for t in targets if isinstance(t, ast.Name)}

    def _check_class_body(self, node: ast.ClassDef, enum: bool) -> None:
        self._check_class_names(node)
        for stmt in node.body:
            if enum and isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) and stmt.name.startswith("_") and stmt.name.endswith("_") \
                    and stmt.name not in SPECIAL_METHODS:
                self.report("S403", stmt, f"`{stmt.name}`: Enum reserves names that start and end with `_`")
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Pass)):
                continue
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
                continue
            if isinstance(stmt, ast.AnnAssign) and not enum:
                value = stmt.value
                if isinstance(value, (ast.List, ast.Dict, ast.Set)):
                    self.report("S113", value, "a mutable field default is shared by all instances")
                elif isinstance(value, ast.Call) and _decorator_name(value) == "field":
                    for kw in value.keywords:
                        if kw.arg is not None and kw.arg not in FIELD_OPTIONS:
                            self.report("S129", kw.value, f"field option `{kw.arg}` is not in the subset: "
                                                          f"construction and equality must involve every field")
                continue
            if isinstance(stmt, ast.Assign) and enum and (self._is_constant_expr(stmt.value) or _is_auto(stmt.value)):
                continue
            self.report("S129", stmt, "class attributes are shared mutable state")

    # --- expressions ------------------------------------------------------------------------------

    def visit_Constant(self, node: ast.Constant) -> None:
        if isinstance(node.value, (float, complex)):
            self.report("D307", node, f"`{self.src.segment(node)}` is a floating-point literal")

    def visit_BinOp(self, node: ast.BinOp) -> None:
        if isinstance(node.op, ast.Div):
            self.report("D307", node, "`/` produces a float; use `//`")
        elif isinstance(node.op, ast.Mod) and isinstance(node.left, (ast.Constant, ast.JoinedStr)) \
                and (not isinstance(node.left, ast.Constant) or isinstance(node.left.value, str)):
            self.report("S122", node, "`%` formatting")
        elif isinstance(node.op, ast.Mult):
            for display, count in ((node.left, node.right), (node.right, node.left)):
                if isinstance(display, ast.List) and any(self._is_mutable_display(e) for e in display.elts):
                    fix = None
                    if len(display.elts) == 1:
                        start, end = self.src.node_range(node)
                        elt = self.src.segment(display.elts[0])
                        fix = Fix("build a new element for each position",
                                  (Edit(start, end, f"[{elt} for _ in range({self.src.segment(count)})]"),))
                    self.report("S114", node, "every position of the result holds the same mutable object", fix)

    def _is_mutable_display(self, expr: ast.expr) -> bool:
        if isinstance(expr, (ast.List, ast.Dict, ast.Set, ast.ListComp, ast.DictComp, ast.SetComp)):
            return True
        return isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Mult) and (
            isinstance(expr.left, ast.List) or isinstance(expr.right, ast.List))

    def visit_Compare(self, node: ast.Compare) -> None:
        operands = [node.left, *node.comparators]
        directions = {"<" if isinstance(op, (ast.Lt, ast.LtE)) else ">" if isinstance(op, (ast.Gt, ast.GtE))
                      else "=" for op in node.ops}
        equal = all(isinstance(op, ast.Eq) for op in node.ops)
        if len(node.ops) > 1 and (len(directions) > 1 or "=" in directions) and not equal:
            self.report("C206", node, "a comparison chain must go in one direction: only < and <=, only > and >=, or only ==")
        for op, left, right in zip(node.ops, operands, operands[1:]):
            none_side = any(isinstance(e, ast.Constant) and e.value is None for e in (left, right))
            # `x is Color.RED` compares members of an Enum class. The types tell.
            member = len(node.ops) == 1 and any(isinstance(e, ast.Attribute) and isinstance(e.value, ast.Name) for e in (left, right))
            if isinstance(op, (ast.Is, ast.IsNot)) and not none_side and not member:
                edit = fixes.operator_gap_edit(self.src, left, right, {"is not": "!=", "is": "=="})
                fix = Fix("compare values", (edit,)) if edit is not None else None
                self.report("S111", node, "`is` compares object identity", fix)
            elif isinstance(op, (ast.Eq, ast.NotEq)) and none_side:
                edit = fixes.operator_gap_edit(self.src, left, right, {"!=": "is not", "==": "is"})
                fix = Fix("use `is`", (edit,)) if edit is not None else None
                self.report("C201", node, "compare with None using `is`", fix)

    def visit_JoinedStr(self, node: ast.JoinedStr) -> None:
        parent = self.parent.get(node)
        if isinstance(parent, ast.FormattedValue):
            return                            # a format spec; reported on the field
        for value in node.values:
            if not isinstance(value, ast.FormattedValue):
                continue
            spec = formats.literal(value)
            # With a format spec Python gives a debug field no implicit !r.
            debug = False
            if value.format_spec is not None:
                end = self.src.node_range(value.format_spec)[0]
                debug = "=" in self.src.text[self.src.node_range(value.value)[1]:end]
            if value.conversion != -1 or debug:
                self.report("S122", value, f"no conversions (`!r`) or debug fields (`=`); {formats.FIELDS}")
            elif spec is None or formats.width(spec, True) is None and formats.width(spec, False) is None:
                self.report("S122", value, formats.FIELDS)

    def visit_TemplateStr(self, node: ast.AST) -> None:
        self.report("S122", node, "template strings are not in the 2027 edition")

    def visit_Slice(self, node: ast.Slice) -> None:
        match node:
            case ast.Slice(step=None):
                return
            case ast.Slice(lower=None, upper=None, step=ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=n))) if type(n) is int and n == 1:
                return
            case _:
                self.report("D305", node, "only `[::-1]` can have a step")

    def visit_Starred(self, node: ast.Starred) -> None:
        if not isinstance(node.ctx, ast.Load) or not isinstance(self.parent.get(node), (ast.List, ast.Tuple, ast.Set)):
            self.report("D308", node, "a star can stand only in a list, tuple or set display")

    def visit_DictComp(self, node: ast.DictComp) -> None:
        if node.value is None:                          # pyright: ignore[reportUnnecessaryComparison]  since Python 3.15
            self.report("D308", node, "`**` unpacking is not in the 2027 edition")

    def visit_keyword(self, node: ast.keyword) -> None:
        if node.arg is None:
            self.report("D308", node.value, "`**` unpacking is not in the 2027 edition")

    def visit_Lambda(self, node: ast.Lambda) -> None:
        parent = self.parent.get(node)
        if isinstance(parent, ast.Call) and any(a is node for a in parent.args):
            return
        if isinstance(parent, ast.keyword) and isinstance(self.parent.get(parent), ast.Call):
            return
        self.report("S112", node, "a lambda may only be written directly as a call argument (closures bind late)")

    def visit_GeneratorExp(self, node: ast.GeneratorExp) -> None:
        parent = self.parent.get(node)
        if isinstance(parent, ast.Call) and len(parent.args) == 1 and parent.args[0] is node:
            name = _call_name(parent)
            if name in GENEXP_CONSUMERS or (name in self.words and self.in_spec(node)) \
                    or (isinstance(parent.func, ast.Attribute) and parent.func.attr == "join"):
                for keyword in parent.keywords:
                    if not _is_inert(keyword.value):
                        self.report("S116", keyword.value, "this argument is evaluated before the generator expression "
                                                           "next to it runs; assign it to a name first")
                return
        self.report("S116", node, "a generator expression is a lazy iterator; it may only be passed directly to "
                                  "a consumer that uses it up at once")

    def visit_Await(self, node: ast.Await) -> None:
        if self.spec_block(node) is not None:
            self.report("S124", node, "ghost code cannot await")
            return
        if any(isinstance(a, _COMPREHENSIONS) for a in self._ancestors_in_function(node)):
            self.report("S130", node, "`await` inside a comprehension")
            return
        parent = self.parent.get(node)
        if isinstance(parent, (ast.Expr, ast.Return)):
            return
        if isinstance(parent, ast.Assign) and parent.value is node and all(
                isinstance(t, ast.Name) or (isinstance(t, ast.Tuple) and all(isinstance(e, ast.Name) for e in t.elts))
                for t in parent.targets):
            return
        if isinstance(parent, ast.AnnAssign) and parent.value is node and isinstance(parent.target, ast.Name):
            return
        stmt = next((a for a in self.ancestors(node) if isinstance(a, ast.stmt)), None)
        fix = self._split_awaits_fix(stmt) if stmt is not None else None
        self.report("S130", node, "`await` inside a larger expression: evaluation order and exceptions become "
                                  "hard to read; give each await its own statement", fix)

    def _ancestors_in_function(self, node: ast.AST) -> Iterator[ast.AST]:
        for anc in self.ancestors(node):
            if isinstance(anc, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                return
            yield anc

    def _split_awaits_fix(self, stmt: ast.stmt) -> Fix | None:
        """Hoist the awaits of one statement into statements of their own, when that keeps CPython's order.

        Safe only if nothing evaluated before the last await can raise: every non-await operand that CPython
        evaluates before it must be a name or a constant.
        """
        if not isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.Return, ast.Expr)) or stmt.value is None:
            return None
        if isinstance(stmt, ast.Assign) and not all(isinstance(t, ast.Name) for t in stmt.targets):
            return None
        indent = self.src.indent_of(stmt.lineno)
        if self.src.char_col(stmt.lineno, stmt.col_offset) != len(indent) or stmt.lineno != stmt.end_lineno:
            return None
        order: list[ast.AST] = []

        def post_order(node: ast.AST) -> bool:
            if isinstance(node, (ast.BoolOp, ast.IfExp, ast.Lambda, *_COMPREHENSIONS)):
                return False
            if isinstance(node, ast.Await):
                if any(isinstance(n, ast.Await) for n in ast.walk(node.value)):
                    return False
                order.append(node)
                return True
            for child in ast.iter_child_nodes(node):
                if isinstance(child, _OPERATOR_NODES):
                    continue
                if not post_order(child):
                    return False
            order.append(node)
            return True

        if not post_order(stmt.value):
            return None
        awaits = [n for n in order if isinstance(n, ast.Await)]
        if not awaits:
            return None
        last = max(i for i, n in enumerate(order) if isinstance(n, ast.Await))
        if any(not isinstance(n, (ast.Await, ast.Name, ast.Constant)) for n in order[:last]):
            return None
        used = {n.id for n in ast.walk(self.tree) if isinstance(n, ast.Name)} | BUILTIN_NAMES
        lines: list[str] = []
        edits: list[Edit] = []
        counter = 0
        for aw in awaits:
            counter += 1
            while f"awaited_{counter}" in used:
                counter += 1
            fresh = f"awaited_{counter}"
            lines.append(f"{indent}{fresh} = {self.src.segment(aw)}\n")
            start, end = self.src.node_range(aw)
            edits.append(Edit(start, end, fresh))
        line_start = self.src.line_starts[stmt.lineno - 1]
        edits.append(Edit(line_start, line_start, "".join(lines)))
        return Fix("give each await its own statement", tuple(edits))

    def visit_Call(self, node: ast.Call) -> None:
        name = _call_name(node)
        if name == "zip" and _keyword(node, "strict") is None:
            close = self.src.node_range(node)[1] - 1
            start = self.src.node_range(node)[0]
            before = self.src.text[start:close].rstrip()
            cut = start + len(before)
            sep = "" if before.endswith("(") else " " if before.endswith(",") else ", "
            self.report("C202", node, "`zip` silently stops at the shortest argument",
                        Fix("add strict=True", (Edit(cut, cut, f"{sep}strict=True"),)))
        elif name == "zip" and (strict := _keyword(node, "strict")) is not None \
                and not (isinstance(strict.value, ast.Constant) and strict.value.value is True):
            low, high = self.src.node_range(strict.value)
            self.report("C202", node, "`strict` must be `True`", Fix("write strict=True", (Edit(low, high, "True"),)))
        if name in ALL_CLAUSES:
            self._check_clause(node, name)
        elif name in self.words and not self.in_spec(node):
            self.report("S123", node, f"`{name}` exists only in specifications")
        if name in ("gather", "gather_all") or name in self.async_functions:
            self._check_coroutine_call(node, name)
        if name in ("gather", "gather_all"):
            self._check_gather_shape(node, name)
        if name in VIEW_FUNCTIONS:
            self._check_view_use(node, name)

    def _check_clause(self, node: ast.Call, name: str) -> None:
        block = self.spec_block(node)
        parent = self.parent.get(node)
        if block is None:
            if name in PROOF_STATEMENTS and self.in_ghost_function(node) and isinstance(parent, ast.Expr):
                return
            self.report("S123", node, f"`{name}(...)` must be inside an `if SPEC:` block")
            return
        kind = block[1]
        if not isinstance(parent, ast.Expr):
            self.report("S123", node, f"`{name}(...)` must be a statement of its own")
            return
        if kind == "proof" and name not in PROOF_STATEMENTS:
            self.report("S123", node, f"`{name}` belongs in the block at the start of a "
                                      f"{'function' if name in CONTRACT_CLAUSES else 'loop'}, before any proof steps")

    def _check_coroutine_call(self, node: ast.Call, name: str | None) -> None:
        parent = self.parent.get(node)
        if isinstance(parent, ast.Await) or self.spec_block(node) is not None:
            return
        if isinstance(parent, ast.Call) and _call_name(parent) == "gather" and any(a is node for a in parent.args):
            return
        if isinstance(parent, ast.GeneratorExp) and parent.elt is node:
            grand = self.parent.get(parent)
            if isinstance(grand, ast.Call) and _call_name(grand) == "gather_all" and grand.args and grand.args[0] is parent:
                return
        self.report("S131", node, f"the coroutine from `{name}(...)` must be awaited at once or passed directly "
                                  f"to gather or gather_all; its body runs only when awaited")

    def _check_gather_shape(self, node: ast.Call, name: str) -> None:
        if name == "gather":
            if node.keywords:
                self.report("S133", node, "gather takes no keyword arguments")
            if not 2 <= len(node.args) <= 6:
                self.report("S133", node, f"gather takes 2 to 6 calls, not {len(node.args)}; "
                                          f"use gather_all for a varying number")
            for arg in node.args:
                if not isinstance(arg, ast.Call):
                    self.report("S133", arg, "each argument of gather must be a call written in place")
            return
        if len(node.args) != 1 or not isinstance(node.args[0], ast.GeneratorExp) \
                or not isinstance(node.args[0].elt, ast.Call):
            self.report("S133", node, "gather_all takes one generator expression whose element is a call")
        for kw in node.keywords:
            if kw.arg != "limit":
                self.report("S133", kw.value, f"gather_all has no keyword `{kw.arg}`")
            elif isinstance(kw.value, ast.Constant) and kw.value.value is not None and (
                    not isinstance(kw.value.value, int) or isinstance(kw.value.value, bool) or kw.value.value < 1):
                self.report("S133", kw.value, "limit must be None or an int of at least 1")
        if node.args and isinstance(node.args[0], ast.GeneratorExp):
            genexp = node.args[0]
            bound = {n.id for g in genexp.generators for n in _names_in_target(g.target)}
            for sub in ast.walk(genexp):
                if isinstance(sub, ast.Lambda):
                    params = {a.arg for a in sub.args.posonlyargs + sub.args.args + sub.args.kwonlyargs}
                    captured = {n.id for n in ast.walk(sub.body) if isinstance(n, ast.Name)} - params
                    for var in sorted(captured & bound):
                        self.report("S134", sub, f"the lambda captures `{var}`; every child would see its last value")

    def _check_view_use(self, node: ast.Call, name: str) -> None:
        parent = self.parent.get(node)
        if isinstance(parent, ast.Assign) and isinstance(parent.targets[0], ast.Subscript) and isinstance(parent.targets[0].slice, ast.Slice):
            return                                                 # `xs[a:b] = reversed(ys)` uses it up
        if isinstance(parent, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Return, ast.NamedExpr,
                               ast.Tuple, ast.List, ast.Set, ast.Dict, ast.arguments)):
            self.report("S115", node, f"`{name}` is an iterator; use it directly in a for, a comprehension or a consuming call")

    # --- per-function analyses --------------------------------------------------------------------

    def _function_nodes(self, fn: FunctionNode) -> Iterator[ast.AST]:
        """Nodes of the function's own scope: nested functions and classes are excluded."""
        stack: list[ast.AST] = [*fn.args.posonlyargs, *fn.args.args, *fn.args.kwonlyargs, *fn.body]
        while stack:
            node = stack.pop()
            yield node
            for child in ast.iter_child_nodes(node):
                if not isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    stack.append(child)

    def check_function_scope(self, fn: FunctionNode) -> None:
        nodes = list(self._function_nodes(fn))
        self._check_block_bindings(nodes)
        if not any(_decorator_name(d) in ("ghost", "lemma") for d in fn.decorator_list):
            self._check_ghost_names(fn, nodes)
        self._check_mut_rebinding(fn, nodes)

    def _check_block_bindings(self, nodes: list[ast.AST]) -> None:
        blocks: list[tuple[str, ast.AST, ast.AST]] = []           # (name, block, binder)
        for node in nodes:
            if isinstance(node, ast.For):
                blocks += [(n.id, node, n) for n in _names_in_target(node.target)]
            elif isinstance(node, ast.ExceptHandler) and node.name is not None:
                blocks.append((node.name, node, node))
            elif isinstance(node, ast.With):
                for item in node.items:
                    if item.optional_vars is not None:
                        blocks += [(n.id, node, n) for n in _names_in_target(item.optional_vars)]
            elif isinstance(node, ast.match_case):
                blocks += [(name, node, node) for name in _pattern_names(node.pattern)]
        blocks = [b for b in blocks if b[0] != "_"]             # it is never read, so it can be bound anywhere
        if not blocks:
            return
        names = {b[0] for b in blocks}
        for name, block, binder in blocks:
            for other_name, other_block, _ in blocks:
                if other_name == name and other_block is not block and self.is_within(binder, other_block) \
                        and binder is not other_block:
                    self.report("S126", binder, f"`{name}` is rebound inside the block that binds it")
        for node in nodes:
            if isinstance(node, ast.Name) and node.id in names and not self.locally_bound(node):
                binders = [block for name, block, _ in blocks if name == node.id]
                if not any(self.is_within(node, b) for b in binders) and self._reached_by(node, binders):
                    self.report("S126", node, f"`{node.id}` can still have the value that a for, except, with or case block gave it; "
                                              f"assign to it first, or keep the value in another variable")

    def _reached_by(self, node: ast.Name, blocks: list[ast.AST]) -> bool:
        """Whether one of the blocks, which bind the name, can have been the last one to bind it when `node` is evaluated."""
        above = [*self.ancestors(node)]
        if isinstance(node.ctx, ast.Store) and not isinstance(above[0], ast.AugAssign):
            return False
        child: ast.AST = node
        for parent in above:
            for earlier in _before(child, parent):
                if any(self.is_within(b, earlier) for b in blocks):
                    return True
                if _assigns(earlier, node.id):
                    return False
            if isinstance(parent, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                return False
            if isinstance(parent, ast.stmt) and not isinstance(parent, ast.If) and any(self.is_within(b, parent) for b in blocks):
                return True                                     # in an earlier round of a loop, or in another part of a `try`
            child = parent
        return False

    def _check_ghost_names(self, fn: FunctionNode, nodes: list[ast.AST]) -> None:
        params = {a.arg for a in fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs}
        executable: set[str] = set(params)
        ghost_targets: list[ast.Name] = []
        for node in nodes:
            if not isinstance(node, ast.Name) or self.locally_bound(node):
                continue
            block = self.spec_block(node)
            if block is None:
                executable.add(node.id)
            elif block[1] == "proof" and isinstance(node.ctx, ast.Store):
                ghost_targets.append(node)
        for target in ghost_targets:
            if target.id in executable:
                self.report("S124", target, f"the proof block assigns `{target.id}`, which executable code uses; "
                                            f"CPython would then treat it as a local everywhere in the function")
            elif target.id in self.module_names or target.id in BUILTIN_NAMES:
                self.report("S125", target, f"ghost variable `{target.id}` shadows a global or builtin name; "
                                            f"CPython makes it local to the whole function")

    def _check_mut_rebinding(self, fn: FunctionNode, nodes: list[ast.AST]) -> None:
        protected: set[str] = set()
        for arg in fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs:
            ann = arg.annotation
            if isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name) and ann.value.id == "Mut":
                protected.add(arg.arg)
        positional = fn.args.posonlyargs + fn.args.args
        if any(_decorator_name(d) == "mutating" for d in fn.decorator_list) and positional:
            protected.add(positional[0].arg)
        if not protected:
            return
        for node in nodes:
            bound = [n.id for n in _names_in_target(node.target)] if isinstance(node, ast.For) \
                else list(_pattern_names(node.pattern)) if isinstance(node, ast.match_case) \
                else [node.name] if isinstance(node, ast.ExceptHandler) and node.name is not None else []
            for rebound in protected.intersection(bound):
                self.report("S139", node.pattern if isinstance(node, ast.match_case) else node,
                            f"this rebinds the local name `{rebound}`; use another name")
            if not isinstance(node, (ast.Assign, ast.AnnAssign)):
                continue
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            for name in (n for t in targets for n in _names_in_target(t)):
                if name.id not in protected or not isinstance(name.ctx, ast.Store):
                    continue
                fix = None
                value = node.value
                empty = ((isinstance(value, ast.List) and not value.elts)
                         or (isinstance(value, ast.Dict) and not value.keys)
                         or (isinstance(value, ast.Call) and _call_name(value) in ("list", "dict", "set")
                             and not value.args and not value.keywords))
                if empty and isinstance(node, ast.Assign) and node.targets == [name]:
                    start, end = self.src.node_range(node)
                    fix = Fix("clear in place", (Edit(start, end, f"{name.id}.clear()"),))
                self.report("S139", name, f"rebinding `{name.id}` changes only the local name; the caller keeps the "
                                          f"old object", fix)

    # --- shadowing --------------------------------------------------------------------------------

    def check_shadowing(self) -> None:
        for node in ast.walk(self.tree):
            if self.in_trusted(node):
                continue
            parent = self.parent.get(node)
            in_class_body = isinstance(parent, ast.ClassDef)
            names: list[tuple[str, ast.AST]] = []
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
                stmt = parent
                if isinstance(stmt, (ast.Assign, ast.AnnAssign)) and isinstance(self.parent.get(stmt), ast.ClassDef):
                    continue
                names.append((node.id, node))
            elif isinstance(node, ast.arg):
                names.append((node.arg, node))
            elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and not in_class_body:
                names.append((node.name, node))
            elif isinstance(node, ast.alias) and node.name != "*":
                names.append((node.asname or node.name.split(".")[0], parent or node))
            elif isinstance(node, ast.ExceptHandler) and node.name is not None:
                names.append((node.name, node))
            elif isinstance(node, ast.match_case):
                names += [(n, node.pattern) for n in _pattern_names(node.pattern)]
            for name, where in names:
                if name in BUILTIN_NAMES:
                    self.report("S109", where, f"`{name}` shadows a builtin")
                elif name in ALL_CLAUSES | self.words and _can_be_called(node):
                    self.report("S109", where, f"`{name}(...)` is part of the language of specifications")
