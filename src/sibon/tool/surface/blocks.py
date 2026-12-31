"""Parsing, and the `if SPEC:` blocks of the parsed file."""
from __future__ import annotations

import ast
import copy
from collections.abc import Iterable, Sequence
from typing import TypeGuard, cast

from sibon.tool.source import SourceFile
from sibon.tool.surface.definitions import Definition, Problem, check_names, definition_of, expand
from sibon.tool.surface.names import CONTRACT_CLAUSES, LOOP_CLAUSES

type FunctionNode = ast.FunctionDef | ast.AsyncFunctionDef
type LoopNode = ast.For | ast.While

# What finds the place for each function that inserts.
_PLACES = {"insort": "bisect_right", "insort_right": "bisect_right", "insort_left": "bisect_left"}
_COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


def parse(src: SourceFile) -> ast.Module:
    return parse_program(src)[0]


def parse_program(src: SourceFile, objects: bool = True) -> tuple[ast.Module, list[tuple[str, ast.AST, str]]]:
    """The file, in which no block has both clauses and proof steps, and no clause uses a name for an expression.

    The first block of a function or a loop can go on with proof steps after its clauses. They become a block of their
    own, so that everything that reads the tree sees one form. Some other forms become simpler ones with the same meaning.
    The second result is what is wrong with the base classes and the models of the whole program, with the codes. `objects`: `__init__` methods return the object.
    """
    from sibon.tool.surface import agree, aliases, plain
    from sibon.tool.surface.inherit import flatten                 # it uses this module

    tree = parse_and_check(src)[0]
    aliases.expand(tree)
    problems = [("S141", *p) for p in agree.problems_of(tree)] or [("D304", *p) for p in flatten(tree, lambda node: src.order(node)[0])]
    simpler = _Simpler()
    simpler.visit(tree)
    if simpler.lengths:
        _import_words(tree)
        for method in simpler.lengths:
            _natural(method)
    if not problems:
        problems = [("S141", *p) for p in agree.derive(tree)]
    if objects:
        plain.convert(tree)
    return tree, problems


class _Names(ast.NodeTransformer):
    def __init__(self, replaced: dict[str, ast.expr]) -> None:
        self.replaced = replaced

    def visit_Name(self, node: ast.Name) -> ast.expr:
        found = self.replaced.get(node.id)
        return node if found is None else _placed(found, node)


class _Simpler(ast.NodeTransformer):
    """`del d[k]` becomes the call that Python makes, and `insort(xs, x)` an `insert` at the place that `bisect_right` finds.
    A `@classmethod` becomes a `@staticmethod` that names its class, and so does `Self`: no class has subclasses.
    """

    def __init__(self) -> None:
        self.itself = _Names({})                                   # replaces `Self`
        self.has_self = False
        self.lengths: list[FunctionNode] = []                      # `__len__` methods
        self.items = 0                                             # inserted ones that have a name
        self.inserting: dict[str, str] = {}                        # the names of `insort` and the like, and what finds the place

    def visit_ImportFrom(self, node: ast.ImportFrom) -> ast.stmt:
        self.has_self |= node.module == "typing" and any(a.name == "Self" and a.asname is None for a in node.names)
        if node.module == "bisect" and node.level == 0:
            found = {a.asname or a.name: _PLACES[a.name] for a in node.names if a.name in _PLACES}
            node.names += [ast.copy_location(ast.alias(n, f"%{n}"), node) for n in sorted({*found.values()} - {*self.inserting.values()})]
            self.inserting |= found
        return node

    def visit_ClassDef(self, node: ast.ClassDef) -> ast.stmt:
        name = ast.Name(node.name, ast.Load())
        params: list[ast.expr] = [ast.Name(p.name, ast.Load()) for p in node.type_params if isinstance(p, ast.TypeVar)]
        whole = ast.Subscript(name, params[0] if len(params) == 1 else ast.Tuple(params, ast.Load()), ast.Load()) if params else name
        self.itself = _Names({"Self": whole} if self.has_self else {})
        self.generic_visit(node)
        for method in node.body:
            if isinstance(method, (ast.FunctionDef, ast.AsyncFunctionDef)):
                self._classmethod(method, name)
                if method.name == "__len__":
                    self.lengths.append(method)
        self.itself = _Names({})
        return node

    def generic_visit(self, node: ast.AST) -> ast.AST:
        if isinstance(node, (ast.arg, ast.AnnAssign)) and node.annotation is not None:
            node.annotation = self.itself.visit(node.annotation)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.returns is not None:
            node.returns = self.itself.visit(node.returns)
        return super().generic_visit(node)

    def _classmethod(self, node: FunctionNode, owner: ast.Name) -> None:
        marks = [d for d in node.decorator_list if isinstance(d, ast.Name) and d.id == "classmethod"]
        params = node.args.posonlyargs or node.args.args
        names = [n.arg if isinstance(n, ast.arg) else n.id for n in ast.walk(node)
                 if isinstance(n, ast.arg) or isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)]
        names += [n.name for n in ast.walk(node) if isinstance(n, (ast.ExceptHandler, ast.MatchAs)) and n.name is not None]
        if marks and len(params) > len(node.args.defaults) and params[0].annotation is None and names.count(params[0].arg) == 1 \
                and owner.id not in names:
            marks[0].id = "staticmethod"
            _Names({params.pop(0).arg: owner}).generic_visit(node)

    def visit_Expr(self, node: ast.Expr) -> ast.stmt | list[ast.stmt]:
        self.generic_visit(node)
        match node.value:
            case ast.Call(ast.Name(name), [row, item], []) if name in self.inserting:
                pass
            case _:
                return node
        match row:
            case ast.Call(ast.Attribute(table, "setdefault"), [key, _], []):
                same: ast.expr = ast.copy_location(ast.Subscript(table, key, ast.Load()), row)
            case _:
                same = row
        if any(isinstance(n, ast.Call) for n in ast.walk(same)):
            return node
        call, before = node.value, list[ast.stmt]()
        if isinstance(row, ast.Name) and any(isinstance(n, ast.Call) for n in ast.walk(item)):      # it is evaluated once
            self.items += 1
            given = f"%item{self.items}"
            before = [ast.copy_location(ast.Assign([ast.copy_location(ast.Name(given, ast.Store()), item)], item), node)]
            item = ast.copy_location(ast.Name(given, ast.Load()), item)
        finds = ast.copy_location(ast.Name(f"%{self.inserting[name]}", ast.Load()), call)
        place = ast.copy_location(ast.Call(finds, [copy.deepcopy(same), copy.deepcopy(item)], []), call)
        method = ast.copy_location(ast.Attribute(row, "insert", ast.Load()), call)
        node.value = ast.copy_location(ast.Call(method, [place, item], []), call)
        return [*before, node]

    def visit_Delete(self, node: ast.Delete) -> list[ast.stmt]:
        found: list[ast.stmt] = []
        for target in node.targets:
            if isinstance(target, ast.Subscript):
                method = ast.copy_location(ast.Attribute(target.value, "__delitem__", ast.Load()), target)
                call = ast.copy_location(ast.Call(method, [target.slice], []), target)
                found.append(ast.copy_location(ast.Expr(call), node))
        return found


def _natural(node: FunctionNode) -> None:
    """`len` raises an exception if `__len__` returns a negative number, so its contract excludes that."""
    clause = ast.parse("if SPEC:\n    ensures(lambda r: r >= 0)").body[0]
    assert isinstance(clause, ast.If)
    for part in ast.walk(clause):
        if isinstance(part, (ast.expr, ast.stmt, ast.arg)):
            ast.copy_location(part, node.returns or node)
    block = contract_block(node)
    if block is not None:
        block.body.append(clause.body[0])
    else:
        node.body.insert(int(has_docstring(node.body)), clause)


def _import_words(tree: ast.Module) -> None:
    """Import the words of `_natural`, unless the module uses one without an import: that is an error of its own."""
    missing = {"SPEC", "ensures"} - {a.asname or a.name for s in tree.body if isinstance(s, ast.ImportFrom) for a in s.names}
    if missing and not any(isinstance(n, ast.Name) and n.id in missing for n in ast.walk(tree)):
        line = ast.ImportFrom("sibon", [ast.alias(n) for n in sorted(missing)], 0)
        for node in (line, *line.names):
            ast.copy_location(node, tree.body[0])
        first = next(i for i, s in enumerate(tree.body)
                     if not (isinstance(s, ast.ImportFrom) and s.module == "__future__" or i == 0 and has_docstring(tree.body)))
        tree.body.insert(first, line)


def _placed(expr: ast.expr, at: ast.expr) -> ast.expr:
    """A copy of an expression, all of it at the position of another one."""
    made = copy.deepcopy(expr)
    for node in ast.walk(made):
        if isinstance(node, ast.expr):
            ast.copy_location(node, at)
    return made


class _Unquote(ast.NodeTransformer):
    """`"Meeting"` and `list["Meeting"]` in an annotation become the expressions in the text, which keep their places."""

    def __init__(self, src: SourceFile, tree: ast.Module) -> None:
        self.src = src
        self.literal = {a.asname or a.name for s in tree.body if isinstance(s, ast.ImportFrom) for a in s.names if a.name == "Literal"}
        self.annotated = {a.asname or a.name for s in tree.body if isinstance(s, ast.ImportFrom) for a in s.names if a.name == "Annotated"}

    def visit_arg(self, node: ast.arg) -> ast.arg:
        node.annotation = None if node.annotation is None else self.plain(node.annotation)
        return node

    def visit_AnnAssign(self, node: ast.AnnAssign) -> ast.AnnAssign:
        node.annotation = self.plain(node.annotation)
        return cast(ast.AnnAssign, self.generic_visit(node))

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.stmt:
        return self._function(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.stmt:
        return self._function(node)

    def _function(self, node: FunctionNode) -> ast.stmt:
        node.returns = None if node.returns is None else self.plain(node.returns)
        return cast(ast.stmt, self.generic_visit(node))

    def plain(self, expr: ast.expr) -> ast.expr:
        match expr:
            case ast.Constant(value=str(text)):
                return self._parsed(expr, text)
            case ast.Subscript(value=ast.Name(id=name)) if name in self.literal:
                return expr
            case ast.Subscript(value=ast.Name(id=name), slice=ast.Tuple(elts=[first, *_]) as items) if name in self.annotated:
                items.elts[0] = self.plain(first)
            case ast.Subscript():
                expr.slice = self.plain(expr.slice)
            case ast.Tuple() | ast.List():
                expr.elts = [self.plain(e) for e in expr.elts]
            case _:
                pass
        return expr

    def _parsed(self, node: ast.Constant, text: str) -> ast.expr:
        written = self.src.lines[node.lineno - 1].encode()[node.col_offset:node.end_col_offset]
        if node.lineno != node.end_lineno or written[1:-1] != text.encode() or written[:1] not in (b"'", b'"'):
            return node                                     # the places of its parts would not be known
        try:
            inner = ast.parse(f"({text})", mode="eval").body
        except (SyntaxError, ValueError):
            return node
        for part in ast.walk(inner):
            if isinstance(part, ast.expr):
                part.lineno = part.end_lineno = node.lineno
                part.col_offset += node.col_offset
                part.end_col_offset = (part.end_col_offset or 0) + node.col_offset
        return self.plain(inner)


def parse_and_check(src: SourceFile) -> tuple[ast.Module, list[Problem]]:
    """The same, and what is wrong with the names for expressions."""
    tree = ast.parse(src.text, filename=src.path)
    _Unquote(src, tree).visit(tree)
    found: list[Definition] = []
    problems: list[Problem] = []
    for function in [n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]:
        _split(function.body, 1 if has_docstring(function.body) else 0, CONTRACT_CLAUSES, function, found, problems)
        for loop in [n for n in ast.walk(function) if isinstance(n, (ast.For, ast.While))]:
            _split(loop.body, 0, LOOP_CLAUSES, function, found, problems)
    check_names(tree, found, problems)
    return src.assemble(tree), problems


def _split(body: list[ast.stmt], at: int, clauses: frozenset[str], function: ast.AST, found: list[Definition], problems: list[Problem]) -> None:
    first = body[at] if at < len(body) else None
    if first is None or not is_spec_block(first) or first.orelse:
        return
    count = 0
    for i, stmt in enumerate(first.body):
        if is_clause(stmt, clauses):
            count = i + 1
        elif definition_of(stmt) is None:
            break
    if count == 0:
        return
    end = first.body[count - 1]
    steps = len(first.body) - count
    if any(not is_clause(s, clauses) for s in first.body[:count]):
        kept = first.body[count:]
        first.body = first.body[:count]
        first.body.append(ast.If(first.test, kept, []))         # a proof step can use the names too
        expand(first, function, found, problems)
        rest = first.body.pop()
        assert isinstance(rest, ast.If)
        first.body += rest.body
        count = len(first.body) - steps
    if steps:
        proof = first.body[count:]
        block = ast.copy_location(ast.If(ast.copy_location(ast.Name("SPEC", ast.Load()), first.test), proof, []), proof[0])
        block.end_lineno, block.end_col_offset = first.end_lineno, first.end_col_offset
        del first.body[count:]
        first.end_lineno, first.end_col_offset = end.end_lineno, end.end_col_offset
        body.insert(at + 1, block)


def is_clause(stmt: ast.stmt, names: frozenset[str]) -> bool:
    return isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name) \
        and stmt.value.func.id in names


def is_spec_block(stmt: ast.stmt) -> TypeGuard[ast.If]:
    return isinstance(stmt, ast.If) and isinstance(stmt.test, ast.Name) and stmt.test.id == "SPEC"


def has_docstring(body: Sequence[ast.stmt]) -> bool:
    return bool(body) and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) \
        and isinstance(body[0].value.value, str)


def body_after_docstring(body: list[ast.stmt]) -> list[ast.stmt]:
    return body[1:] if has_docstring(body) else body


def is_rule(name: str, node: FunctionNode) -> bool:
    """Whether a function outside classes only asserts something. It changes nothing that a caller waits for."""
    return "." not in name and isinstance(node.returns, ast.Constant) and node.returns.value is None \
        and any(isinstance(n, ast.Assert) for n in ast.walk(node))


def contract_block(node: FunctionNode) -> ast.If | None:
    return _with_clauses(body_after_docstring(node.body), CONTRACT_CLAUSES)


def loop_block(node: LoopNode) -> ast.If | None:
    return _with_clauses(node.body, LOOP_CLAUSES)


def _with_clauses(body: Sequence[ast.stmt], clauses: frozenset[str]) -> ast.If | None:
    first = body[0] if body else None
    return first if first is not None and is_spec_block(first) and is_clause(first.body[0], clauses) else None


def bound_names(stmts: Iterable[ast.stmt]) -> frozenset[str]:
    """Names assigned by the statements, not counting comprehension variables."""
    found: set[str] = set()

    def visit(node: ast.AST) -> None:
        if isinstance(node, _COMPREHENSIONS):
            targets = {id(n) for g in node.generators for n in ast.walk(g.target)}
            for child in ast.walk(node):
                if isinstance(child, ast.Name) and isinstance(child.ctx, ast.Store) and id(child) not in targets:
                    found.add(child.id)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            found.add(node.id)
        elif isinstance(node, (ast.ExceptHandler, ast.MatchAs)) and node.name is not None:
            found.add(node.name)
        for child in ast.iter_child_nodes(node):
            visit(child)

    for stmt in stmts:
        visit(stmt)
    return frozenset(found - {"_"})
