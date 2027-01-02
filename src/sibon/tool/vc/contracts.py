"""Contracts as formulas, and the conditions that annotations put on values."""
from __future__ import annotations

import ast
from collections.abc import Callable, Collection, Mapping
from dataclasses import dataclass

from sibon.tool.bir import ir
from sibon.tool.bir.lower import Lowerer
from sibon.tool.surface.agree import complete
from sibon.tool.surface.blocks import contract_block, is_rule
from sibon.tool.types.symbols import REFINING, Function, Module, int_literal, literal_value
from sibon.tool.types.ty import DictOf, MapView, Record, SetOf, TupleFix, Ty, Union, element, runtime_class
from sibon.tool.vc.terms import INT, Term, Unsupported, and_, conjuncts, eq, implies, num, or_, quantify, var
from sibon.tool.vc.values import Val, Values, is_sequence

RESULT = "%result"


@dataclass(frozen=True, slots=True)
class Raises:
    exception: str
    condition: ir.Formula | None                # None: nothing is known about when it is raised
    then: ir.Formula | None                     # None: nothing that the function can change has changed
    exact: bool = False                         # not its subclasses
    inferred: bool = False                      # no clause declares it, but a `raise` statement lets it out


@dataclass(frozen=True, slots=True)
class Contract:
    """In `ensures` and `then`, the name `%result` stands for the returned value or the exception."""
    requires: tuple[ir.Formula, ...] = ()
    ensures: tuple[ir.Formula, ...] = ()
    raises: tuple[Raises, ...] = ()
    decreases: tuple[ir.Formula, ...] = ()


def clauses(statements: tuple[ast.stmt, ...] | list[ast.stmt]) -> list[tuple[str, ast.Call]]:
    return [(s.value.func.id, s.value) for s in statements
            if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call) and isinstance(s.value.func, ast.Name)]


def contract_of(fn: Function, lowerer: Lowerer) -> Contract:
    names = {p.name: p.name for p in fn.params}

    def predicate(expr: ast.expr) -> ir.Formula:
        if isinstance(expr, ast.Lambda):
            args = expr.args.posonlyargs + expr.args.args
            return lowerer.formula(expr.body, names | {args[0].arg: RESULT})
        return lowerer.formula(expr, names)

    anything = lowerer.formula(ast.copy_location(ast.Constant(True), fn.node), names) if is_rule(fn.name, fn.node) else None
    block = contract_block(fn.node)
    found = clauses(block.body) if block is not None else []
    return Contract(
        tuple(lowerer.formula(c.args[0], names) for n, c in found if n == "requires"),
        tuple(predicate(c.args[0]) for n, c in found if n == "ensures"),
        tuple(Raises(ast.unparse(c.args[0]), lowerer.formula(c.args[1], names) if len(c.args) > 1 else None,
                     predicate(c.keywords[0].value) if c.keywords else None, exact=complete(fn.node) is not None) for n, c in found if n == "raises")
        + tuple(Raises(e, None, anything, exact=True, inferred=True) for e in fn.escapes),
        tuple(lowerer.formula(a, names) for n, c in found if n == "decreases" for a in c.args))


class Refinements:
    """`Annotated[int, Ge(0)]` and the like, and class invariants.

    `constant` gives the value of a module constant, and `invariant` what an invariant method says about an object.
    """

    def __init__(self, module: Module, values: Values, constant: Callable[[str], Term],
                 invariant: Callable[[Function, Val], Term], parts: Callable[[Function, Val], list[tuple[str, Term]]]) -> None:
        self.module = module
        self.values = values
        self.constant = constant
        self.invariant = invariant
        self.parts = parts
        self.depth = 0
        self.read: dict[str, frozenset[str]] = {}
        self.names: dict[Term, str] = {}                        # the class invariant that a fact comes from

    def of_annotation(self, annotation: ast.expr | None, value: Val) -> Term:
        """What the annotation says about a value beyond its type, including the fields and invariants of records."""
        return and_((self.stated(annotation, value), self.of_type(value)))

    def stated(self, annotation: ast.expr | None, value: Val) -> Term:
        """What the annotation itself says. The rest holds for every value except an object that its own method changes."""
        return self._annotated(annotation, value) if annotation is not None else and_(())

    def invariants(self, value: Val, same: Collection[str] = (), before: Function | None = None) -> list[tuple[str, Term, list[tuple[str, Term]]]]:
        """The invariants of the class of an object, with their names and parts, except those that are only about the fields in `same`.

        `before`: only the ones that are written before this one.
        """
        found: list[tuple[str, Term, list[tuple[str, Term]]]] = []
        for test, part in self.values.cases(value):
            if isinstance(part.ty, Record):
                found += [(m.origin or m.name, implies(test, self.invariant(m, part)), [(text, implies(test, p)) for text, p in self.parts(m, part)])
                          for m in self.module.records[part.ty.name].invariants_before(before) if not self.fields_of(m).issubset(same)]
        self.names |= {fact: name for name, claim, _ in found for fact in conjuncts(claim)}
        return found

    def fields_of(self, invariant: Function) -> frozenset[str]:
        """The fields that an invariant reads, or an empty name for more than fields."""
        if invariant.name not in self.read:
            this = invariant.params[0].name
            fields = [n.attr for n in ast.walk(invariant.node) if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id == this]
            uses = sum(isinstance(n, ast.Name) and n.id == this for n in ast.walk(invariant.node))
            owner = invariant.params[0].ty
            known = {f.name for f in self.module.records[owner.name].fields} if isinstance(owner, Record) else set[str]()
            self.read[invariant.name] = frozenset(fields) if uses == len(fields) and known.issuperset(fields) else frozenset({""})
        return self.read[invariant.name]

    def _head(self, annotation: ast.expr) -> str:
        target = annotation.value if isinstance(annotation, ast.Subscript) else annotation
        return self.module.vocabulary.get(target.id, target.id) if isinstance(target, ast.Name) else ""

    def _annotated(self, annotation: ast.expr, value: Val) -> Term:
        match annotation:
            case ast.Name(id=name) if name in self.module.aliases:
                return self._annotated(self.module.aliases[name], value)
            case ast.BinOp(left=left, right=right):
                return and_((self._annotated(left, value), self._annotated(right, value)))
            case ast.Subscript(slice=index):
                parts = index.elts if isinstance(index, ast.Tuple) else [index]
                head = self._head(annotation)
                if head in ("Mut", "Own"):
                    return self._annotated(index, value)
                if head == "Annotated":
                    member = self._member(self._class(parts[0]), value)
                    return and_((*(implies(test, self._bound(b, v)) for test, v in member for b in parts[1:]),
                                 self._annotated(parts[0], value)))
                if head == "Literal":
                    listed = [literal_value(p) for p in parts]
                    options = [self.values.theory.text(o) if isinstance(o, str) else num(o) for o in listed if o is not None]
                    member = self._member("str" if isinstance(listed[0], str) else "int", value)
                    return and_(implies(test, or_(eq(v.term, o) for o in options)) for test, v in member)
                if head == "tuple":
                    return and_(implies(test, self._elements(parts, v)) for test, v in self._member("tuple", value))
            case _:
                pass
        if self.is_refined(annotation):
            raise Unsupported(f"the refinement in `{ast.unparse(annotation)}`")
        return and_(())

    def _class(self, annotation: ast.expr) -> str:
        while isinstance(annotation, ast.Name) and annotation.id in self.module.aliases:
            annotation = self.module.aliases[annotation.id]
        head = self._head(annotation)
        if isinstance(annotation, ast.Subscript) and head in ("Annotated", "Literal"):
            first = annotation.slice.elts[0] if isinstance(annotation.slice, ast.Tuple) else annotation.slice
            return self._class(first) if head == "Annotated" else "str" if isinstance(literal_value(first), str) else "int"
        named = self.module.newtypes.get(head)
        cls = runtime_class(named) if named is not None else head
        if cls not in ("int", "str", "tuple", "list", "dict", "set", "frozenset"):
            raise Unsupported(f"a refinement of `{ast.unparse(annotation)}`")
        return cls

    def _member(self, cls: str, value: Val) -> list[tuple[Term, Val]]:
        return [(test, part) for test, part in self.values.cases(value) if runtime_class(part.ty) == cls]

    def _elements(self, parts: list[ast.expr], value: Val) -> Term:
        if isinstance(value.ty, TupleFix):
            if len(parts) == 2 and isinstance(parts[1], ast.Constant):      # `tuple[T, ...]`
                parts = [parts[0]] * len(value.ty.items)
            return and_(self._annotated(p, self.values.component(value, i)) for i, p in enumerate(parts))
        return self._each(value, lambda item: self._annotated(parts[0], item))

    def _each(self, value: Val, holds: Callable[[Val], Term]) -> Term:
        elem = element(value.ty)
        assert elem is not None
        theory = self.values.theory
        self.depth += 1
        i = var(f"r@{self.depth}", INT)
        item = theory.at(value.term, i)
        body = holds(Val(item, elem))
        self.depth -= 1
        return quantify("forall", [i], implies(and_((num(0) <= i, i < theory.length(value.term))), body), [(item,)])

    def _bound(self, bound: ast.expr, value: Val) -> Term:
        assert isinstance(bound, ast.Call)
        written = bound.args[0]
        literal = int_literal(written)
        if literal is not None:
            limit = num(literal)
        elif isinstance(written, ast.UnaryOp):
            limit = num(0) - self.constant(ast.unparse(written.operand))
        else:
            limit = self.constant(ast.unparse(written))
        name = self._head(bound.func)
        measured = value.term
        if name in ("MinLen", "MaxLen"):
            theory = self.values.theory
            if value.term.sort not in theory.elements and value.term.sort not in theory.sets:
                raise Unsupported(f"`{name}` on this type")
            measured = theory.on("card", value.term) if value.term.sort in theory.sets else theory.length(value.term)
        match name:
            case "Ge" | "MinLen":
                return limit <= measured
            case "Gt":
                return limit < measured
            case "Lt":
                return measured < limit
            case _:
                return measured <= limit

    def of_type(self, value: Val, inside: tuple[str, ...] = (), before: Function | None = None, broken: Collection[str] = ()) -> Term:
        """The refined fields and the invariants of every record in a value. They hold for every value that a program builds.

        `before`: of the invariants of the value itself, only the ones that are written before this one. `broken`: the names of some
        that may be false.
        """
        ty = value.ty
        if not self._has_refinement(ty, ()):
            return and_(())
        match ty:
            case Record(name):
                if name in inside:
                    raise Unsupported(f"refined fields or invariants in the recursive record `{name}`")
                fields = self.field_annotations(name)
                parts = [(fields[f.name], self.values.field(value, f.name)) for f in self.module.records[name].fields]
                own = [claim for name, claim, _ in self.invariants(value, before=before) if name not in broken]
                return and_((*(and_((self._annotated(a, v), self.of_type(v, (*inside, name)))) for a, v in parts), *own))
            case TupleFix(items):
                return and_(self.of_type(self.values.component(value, i), inside) for i in range(len(items)))
            case Union():
                return and_(implies(test, self.of_type(part, inside)) for test, part in self.values.cases(value))
            case DictOf() | MapView():
                return and_(self._each(column, lambda item: self.of_type(item, inside)) for column in self.values.columns(value))
            case SetOf(elem):
                self.depth += 1
                x = var(f"r@{self.depth}", self.values.theory.sort(elem))
                there = self.values.theory.on("in", value.term, x)
                body = self.of_type(Val(x, elem), inside)
                self.depth -= 1
                return quantify("forall", [x], implies(there, body), [(there,)])
            case _:
                return self._each(value, lambda item: self.of_type(item, inside))

    def field_annotations(self, cls: str) -> Mapping[str, ast.expr]:
        """Those of a record or of an exception class."""
        node = self.module.records[cls].node if cls in self.module.records else self.module.exceptions[cls].node
        return {s.target.id: s.annotation for s in (node.body if node is not None else ())
                if isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name)}

    def _has_refinement(self, ty: Ty, seen: tuple[str, ...]) -> bool:
        match ty:
            case Record(name):
                if name in seen:
                    return False
                fields = self.field_annotations(name)
                return bool(self.module.records[name].invariants) or any(self.is_refined(a) for a in fields.values()) \
                    or any(self._has_refinement(f.ty, (*seen, name)) for f in self.module.records[name].fields)
            case TupleFix(items) | Union(items):
                return any(self._has_refinement(t, seen) for t in items)
            case DictOf(key, value) | MapView(key, value):
                return self._has_refinement(key, seen) or self._has_refinement(value, seen)
            case _:
                elem = element(ty) if is_sequence(ty) or isinstance(ty, SetOf) else None
                return elem is not None and self._has_refinement(elem, seen)

    def is_refined(self, annotation: ast.expr) -> bool:
        return any(isinstance(n, ast.Name) and (self.module.vocabulary.get(n.id, n.id) in REFINING or (
            n.id in self.module.aliases and self.is_refined(self.module.aliases[n.id]))) for n in ast.walk(annotation))
