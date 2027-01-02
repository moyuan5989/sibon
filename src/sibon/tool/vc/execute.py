"""Symbolic execution of BIR by value. It mirrors `bir/model.py`, and turns every check into a goal or an exit.

In the ordinary mode, variables become constants with an equation, joins are guarded facts, and goals are recorded.
In the pure mode, which gives the meaning of specifications and definitions, everything is one term and there are
no goals. A specification is executed in both: once for the goals that make it well defined, once for its term.
"""
from __future__ import annotations

import ast
from collections.abc import Callable, Collection, Generator, Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager, suppress
from dataclasses import dataclass, replace
from functools import partial
from typing import TYPE_CHECKING, Literal

from sibon.tool.bir import ir
from sibon.tool.source import Span
from sibon.tool.surface.blocks import is_rule
from sibon.tool.types.symbols import Function, ParamInfo, has_loop
from sibon.tool.types.table import STR_METHODS
from sibon.tool.types.ty import (
    BOOL, INT, NEVER, NONE, STR, UNKNOWN, Cap, DictOf, Exc, Fn, ListOf, MapView, Record, SetOf, TupleFix, TupleOf, Ty, Union, Unknown, element,
    members, runtime_class, show,
)
from sibon.tool.vc.bits import bit_and, power_of_two
from sibon.tool.vc.contracts import RESULT, Raises, clauses
from sibon.tool.vc.elements import Elements
from sibon.tool.vc.folds import BREAK, RETURN, End, Summary, summary, whole
from sibon.tool.vc.history import History, handed_on, mentions
from sibon.tool.vc.state import Exit, Known, Order, State, Write, assigned, common_place, path_condition, repeating, writes
from sibon.tool.vc.terms import BOOL as BOOL_SORT
from sibon.tool.vc.terms import (
    FALSE, TRUE, Term, Unsupported, and_, apart, compare, conjuncts, eq, implies, ite, mul, not_, num, number_of, offset, or_, quantify, rewrite, substitute,
    subterms, value_of, var, variables,
)
from sibon.tool.vc.texts import text_method
from sibon.tool.vc.theory import CODE_POINTS, TEXT, UNFOLDINGS, lexicographic
from sibon.tool.vc.values import Binding, Lazy, Val, View, is_mapping, is_sequence, joined

if TYPE_CHECKING:
    from sibon.tool.vc.module import Context

INDEX_LIMIT = 2**63
MAX_POWER = 4
MAX_CONSTANT_BITS = 1000
NESTED = 3                                      # calls in calls whose bodies are executed for the caller
MOST_ENDS = 12                                  # ways through such a body
_SET_OPERATIONS = {
    "or": "union", "set.union": "union", "and": "both", "set.intersection": "both", "sub": "minus", "set.difference": "minus",
    "xor": "differ", "set.symmetric_difference": "differ", "set.issubset": "subset", "set.issuperset": "superset",
    "set.isdisjoint": "disjoint",
}


@dataclass(frozen=True, slots=True)
class Goal:
    kind: str
    span: Span
    text: str
    facts: tuple[Term, ...]
    claim: Term
    parts: tuple[tuple[str, Term], ...] = ()        # of a conjunction, only if somebody asks for an explanation
    every_round: str = ""                           # the name of an invariant of the object at the head of a loop, which can do without it


def usual(term: Term) -> Term | None:
    """An index that is counted from the end or cut off in some cases, as it is in all others.

    This serves in patterns, which need not occur in what they are for.
    """
    if term.op == "ite" and term.args[0].op == "<" and term.args[2] in term.args[0].args:
        return term.args[2]
    return None


@dataclass(frozen=True, slots=True)
class _Child:
    """A call in a `gather` whose arguments have been evaluated. For `gather_all`: the elements, and what each one gives."""
    fn: Function
    given: Mapping[str, Val]
    changed: Sequence[tuple[ir.Place, str]]
    asserts: bool
    span: Span
    passed: Sequence[tuple[str, str]] = ()
    elements: Val | None = None
    arguments: Callable[[Val], Mapping[str, Val]] = lambda _: {}


def _changed(fn: Function, args: Sequence[ir.Arg]) -> list[tuple[ir.Place, str]]:
    """The places that a call can change, and the parameters that stand for them."""
    return [(a.place, p.name) for p, a in zip(fn.params, args, strict=True) if p.mode == "mut" and isinstance(a, ir.Use)]


def _listed(name: str, fields: Iterable[str]) -> str:
    return ", ".join(f"{name}.{f}" for f in sorted(fields))


def in_call(call: str, fn: Function, clause: ir.Formula) -> str:
    """A clause of a function in terms of its caller."""
    try:
        made, wanted = (ast.parse(text, mode="eval").body for text in (call, clause.text))
    except SyntaxError:                                                 # the call has more lines
        return clause.text
    if not isinstance(made, ast.Call) or any(isinstance(a, ast.Starred) for a in made.args) or any(k.arg is None for k in made.keywords):
        return clause.text
    args = [made.func.value, *made.args] if isinstance(made.func, ast.Attribute) and "." in fn.name and not fn.static else made.args
    values: dict[str, ast.expr] = {p.name: a for p, a in zip(fn.params, args, strict=False)} | {k.arg: k.value for k in made.keywords if k.arg is not None}
    values |= {n: made if not fn.procedure else ast.Name("result") for n, meaning in clause.names.items() if meaning == RESULT}
    bound = {n.id for n in ast.walk(wanted) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)} \
        | {a.arg for n in ast.walk(wanted) if isinstance(n, ast.Lambda) for a in n.args.args}
    if bound & {n.id for value in values.values() for n in ast.walk(value) if isinstance(n, ast.Name)}:
        return clause.text                                              # a name would get another meaning

    class Given(ast.NodeTransformer):
        def visit_Name(self, node: ast.Name) -> ast.expr:
            return values.get(node.id, node) if node.id not in bound else node

    return ast.unparse(Given().visit(wanted))


class Executor:
    """`unfolding`: how often the functions whose definition is being built can still be unfolded."""

    def __init__(self, context: Context, function: str, pure: bool = False, unfolding: Mapping[str, int] | None = None) -> None:
        self.context = context
        self.theory = context.theory
        self.values = context.values
        self.function = function
        self.goals: list[Goal] = []
        self.assumed: list[Span] = []
        self.state: State | None = State({})
        self.entry: Mapping[str, Binding] = {}
        self.sinks: list[list[Exit]] = []
        self.catching: list[frozenset[str]] = []
        self.passing: frozenset[str] = frozenset()      # what may leave the function if it comes from a `raise` statement
        self.rule = False                               # so may what the contracts of called functions declare
        self.handling: list[Exit] = []
        self.measure: tuple[Term, ...] | None = None
        self.pure = pure
        self.refined = context.refined_locals(function)
        self.where = context.nowhere                    # the statement that is executed
        fn = context.functions.get(function)
        own = fn is not None and "." in function and not fn.static and (fn.invariant or fn.procedure and fn.params[0].mode == "mut")
        self.owner = fn.params[0] if fn is not None and own else None       # an object whose invariants can be broken here
        self.unfolding = unfolding or {}
        self.depth = 0
        self.nested = 0                                 # how many calls were followed to get here
        self.scope = f"{function}." if fn is not None and fn.invariant else ""      # invariants become parts of other formulas
        self.parts = context.parts.get(function, frozenset())       # the helpers whose bodies stand in the place of their calls
        self.broken = context.broken.get(function, frozenset[tuple[Span, str]]())
        self.inside = False                             # whether this is such a body: then the object can be in the middle of a change

    # --- the current state --------------------------------------------------------------------------------

    @property
    def now(self) -> State:
        assert self.state is not None
        return self.state

    @property
    def reachable(self) -> bool:
        return self.state is not None

    def assume(self, *facts: Term) -> None:
        self.state = self.now.knowing(*facts)

    def missing(self, kind: str, span: Span, text: str) -> None:
        """Record that a goal cannot even be stated. Nothing follows from it."""
        if not self.pure:
            self.goals.append(Goal(kind, span, text, (), FALSE))

    def note(self, fact: Term, span: Span, text: str, kind: str, goal: int | None = None) -> None:
        if self.context.known is not None and not self.pure:
            for part in conjuncts(fact):
                self.context.known.setdefault(part, Known(span, text, kind, goal))

    def prove(self, kind: str, claim: Term, span: Span, text: str, parts: Sequence[tuple[str, Term]] = ()) -> None:
        """Record a goal, and rely on it from here on."""
        if self.pure:
            return
        if claim not in (TRUE, *self.now.facts):
            self.note(claim, span, text, kind, len(self.goals))
            self.goals.append(Goal(kind, span, text, self.now.facts, claim, tuple(parts) if len(parts) > 1 else ()))
        claims = conjuncts(claim)
        if kind == "assertion":
            self.context.implied.difference_update(claims)
        else:
            self.context.implied.update(c for c in claims if c not in self.now.facts)
        self.assume(claim)

    def leave(self, kind: str, value: Val | None = None, exception: str = "") -> None:
        self.sinks[-1].append(Exit(kind, self.now, value, exception))
        self.state = None

    def succeeds(self, holds: Term, error: str, asserts: bool, span: Span, text: str) -> None:
        """An operation that raises `error` unless `holds`."""
        if self.pure:
            return
        if asserts or not any(error in names for names in self.catching):
            self.prove(f"no {error}", holds, span, text)
            return
        before = self.now
        self.state = before.branch(not_(holds))
        if self.state is not None:
            self.leave("raise", Val(self.exception(error, ()), Exc(error)), error)
        self.state = before.branch(holds) or before.knowing(FALSE)

    def exception(self, name: str, args: Sequence[Term]) -> Term:
        return self.theory.new(self.theory.sort(Exc(name)), args)

    @contextmanager
    def sink(self) -> Generator[list[Exit]]:
        found: list[Exit] = []
        self.sinks.append(found)
        try:
            yield found
        finally:
            self.sinks.pop()

    @contextmanager
    def aside(self, state: State, pure: bool) -> Generator[None]:
        """Execute from another state and come back. Goals are kept unless `pure`."""
        saved = self.state, self.pure, self.catching, self.passing
        self.state, self.pure, self.catching, self.passing = state, pure, [], frozenset()
        try:
            yield
        finally:
            self.state, self.pure, self.catching, self.passing = saved

    def fresh(self, name: str, ty: Ty) -> Val:
        return Val(self.context.fresh(name, self.theory.sort(ty)), ty)

    def unknown(self, name: str, ty: Ty) -> Val:
        """A new value of which only the type is known."""
        value = self.fresh(name, ty)
        self.assume(self.context.refinements.of_type(value))
        return value

    # --- joins ----------------------------------------------------------------------------------------------

    def join(self, condition: Term, before: State, then: State | None, orelse: State | None) -> State | None:
        if then is None or orelse is None:
            return then or orelse
        known = len(before.facts)
        facts = list(before.facts)
        for guard, side in ((condition, then), (not_(condition), orelse)):
            facts += [f if f in self.context.definitions else implies(guard, f) for f in side.facts[known:]]
        env: dict[str, Binding] = {}
        self.state = State({}, tuple(dict.fromkeys(f for f in facts if f != TRUE)), before.path)
        for name, a in then.env.items():
            b = orelse.env.get(name)
            if b is None:
                continue
            if a is b or a == b:
                env[name] = a
            elif isinstance(a, Val) and isinstance(b, Val):
                try:
                    want = joined(a.ty, b.ty)
                    left, right = self.values.coerce(a, want), self.values.coerce(b, want)
                except Unsupported:
                    continue                                                    # reported if the variable is used
                env[name] = self.named(name, Val(ite(condition, left.term, right.term), want))
        return replace(self.now, env=env)

    def merge(self, states: Sequence[State], before: State) -> State | None:
        """Join states that no single condition tells apart, each under a flag of its own."""
        if len(states) < 2:
            return states[0] if states else None
        first, *rest = states
        flag = self.context.fresh("way", BOOL_SORT)
        shared = 0
        while all(shared < len(s.facts) for s in (first, before)) and first.facts[shared] == before.facts[shared]:
            shared += 1
        start = replace(before, facts=before.facts[:shared])
        return self.join(flag, start, first, self.merge(rest, before))

    def named(self, name: str, value: Val) -> Val:
        """Give a compound value a name, so that terms stay small."""
        if self.pure or name.startswith("%") or not value.term.args or value.term.sort == BOOL_SORT:
            return value
        new = self.fresh(name, value.ty)
        definition = eq(new.term, value.term)
        self.context.definitions.add(definition)
        self.assume(definition)
        return new

    # --- operands ---------------------------------------------------------------------------------------------

    def binding(self, arg: ir.Arg) -> Binding:
        match arg:
            case ir.Const(value):
                return self.values.constant(value)
            case ir.Global(name):
                return self.context.constant(name)
            case ir.Use(place, _, _, ty):
                found = self.lookup(place.root) if not place.path else self.load(place)
                if isinstance(found, Lazy) or isinstance(ty, Unknown) or found.ty == ty:
                    return found
                return self.values.coerce(found, ty)
            case ir.Iterate(source):
                return self.whole(self.view(source))
            case _:
                raise Unsupported("functions as values")

    # --- functions as values ----------------------------------------------------------------------------------

    def function_of(self, arg: ir.Arg, params: Sequence[Ty], result: Ty | None = None) -> Val:
        """A function that is given as an argument. `result`: its type, if the parameter that receives it says so."""
        if isinstance(arg, ir.Use):
            own = self.value(arg)
            if isinstance(own.ty, Fn) and own.ty == Fn(tuple(params), result or own.ty.result):
                return own
        self.depth += 1
        names = [var(f"a@{self.scope}{self.depth}.{i}", self.theory.sort(p)) for i, p in enumerate(params)]
        with self.aside(self.now, pure=True):
            returned = self.applied(arg, [Val(n, p) for n, p in zip(names, params, strict=True)])
        self.depth -= 1
        if result is not None:
            returned = self.values.coerce(returned, result)
        return self.context.arrows.make(names, returned.term, Fn(tuple(params), returned.ty))

    def applied(self, arg: ir.Arg, args: Sequence[Val]) -> Val:
        """The result of a function value. The body of a lambda is executed in the current state."""
        match arg:
            case ir.Closure(params, _, body, result):
                for name, value in zip(params, args, strict=True):
                    self.state = self.now.bind(name, value)
                self.block(body)
                return self.value(result)
            case ir.FunctionRef(name) | ir.BoundMethod(_, name):
                given = [self.value(arg.receiver), *args] if isinstance(arg, ir.BoundMethod) else [*args]
                fn = self.context.functions.get(name)
                if fn is None:
                    return self.compute(ir.Op(name, ()), given, {}, UNKNOWN, self.context.nowhere)
                terms = [self.values.coerce(a, p.ty).term for p, a in zip(fn.params, given, strict=True)]
                return Val(self.context.apply(name, terms, self.unfolding.get(name, UNFOLDINGS)), fn.result)
            case _:
                return self.context.arrows.apply(self.value(arg), args)

    def check_function(self, arg: ir.Arg, args: Sequence[Val], *known: Term) -> None:
        """A lambda must be defined for the arguments that it can get. Any other function value is, by rule S417."""
        if isinstance(arg, ir.BoundMethod):
            self.intact(self.value(arg.receiver), self.where)
        if not self.pure and isinstance(arg, ir.Closure):
            with self.aside(self.now, pure=False):
                self.assume(*known, *(self.context.refinements.of_type(a) for a in args))
                self.applied(arg, args)

    def value(self, arg: ir.Arg) -> Val:
        found = self.binding(arg)
        return self.image(found) if isinstance(found, Lazy) else found

    def truth(self, arg: ir.Arg) -> Term:
        return self.values.coerce(self.value(arg), BOOL).term

    def integer(self, arg: ir.Arg) -> Term:
        return self.values.coerce(self.value(arg), INT).term

    def lookup(self, name: str) -> Binding:
        if name not in self.now.env:
            raise Unsupported(f"the value of `{name.partition('%')[0] or 'a temporary'}` here")
        return self.now.env[name]

    def root(self, name: str) -> Val:
        found = self.lookup(name)
        return self.image(found) if isinstance(found, Lazy) else found

    def load(self, place: ir.Place) -> Val:
        value = self.root(place.root)
        for projection in place.path:
            value = self.project(value, projection)
        return value

    def project(self, value: Val, projection: ir.Projection) -> Val:
        match projection:
            case ir.Field(name):
                return self.values.field(value, name)
            case ir.Item(position):
                return self.values.over(value, lambda t: isinstance(t, TupleFix) and position < len(t.items),
                                        lambda v: self.values.component(v, position))
            case ir.At(index):
                assert index is not None
                return self.subscript(value, self.value(index))

    def indexable(self, value: Val) -> Val:
        """The elements that a loop sees, as a sequence: those of a fixed tuple, or the keys of a dictionary."""
        table = self.mapping(value)
        if table is not None:
            return self.values.columns(table)[0]
        ty = value.ty
        if isinstance(ty, SetOf):
            return Val(self.theory.on("listed", value.term), TupleOf(ty.elem))
        if isinstance(ty, Union):
            fitting = [m for m in ty.members if is_sequence(m) or m == STR]
            if len(fitting) == 1:
                return self.values.coerce(value, fitting[0])
        if isinstance(ty, TupleFix):
            elem = element(ty)
            if elem is not None:
                return self.values.coerce(value, TupleOf(elem))
        if is_sequence(ty) or ty == STR:
            return value
        raise Unsupported(f"elements of `{show(ty)}`")

    def mapping(self, value: Val) -> Val | None:
        """The value as a dictionary, if it is one."""
        if isinstance(value.ty, Union):
            fitting = [m for m in value.ty.members if is_mapping(m)]
            others = [m for m in value.ty.members if is_sequence(m) or isinstance(m, TupleFix) or m == STR]
            return self.values.coerce(value, fitting[0]) if len(fitting) == 1 and not others else None
        return value if is_mapping(value.ty) else None

    def key(self, table: Val, key: Val) -> Term:
        assert isinstance(table.ty, (DictOf, MapView))
        return self.values.coerce(key, table.ty.key).term

    def entry_of(self, table: Val, key: Term) -> Val:
        assert isinstance(table.ty, (DictOf, MapView))
        return Val(self.theory.on("get", table.term, key), table.ty.value)

    def subscript(self, value: Val, index: Val) -> Val:
        table = self.mapping(value)
        if table is not None:
            return self.entry_of(table, self.key(table, index))
        return self.element(value, self.values.coerce(index, INT).term)

    def check_subscript(self, value: Val, index: Val, asserts: bool, span: Span) -> None:
        """The obligation of `value[index]`."""
        error = "IndexError" if self.mapping(value) is None else "KeyError"
        self.succeeds(self.has_element(value, index), error, asserts, span, self.context.source(span))

    def has_element(self, value: Val, index: Val) -> Term:
        table = self.mapping(value)
        return self.in_range(value, self.values.coerce(index, INT).term) if table is None else \
            self.theory.on("has", table.term, self.key(table, index))

    def location(self, value: Val, index: Val) -> Term:
        """The key, or the index counted from the start. Two subscripts reach the same element if theirs are equal."""
        table = self.mapping(value)
        if table is not None:
            return self.key(table, index)
        return self.position(self.values.coerce(index, INT).term, self.theory.length(self.indexable(value).term))

    def position(self, index: Term, length: Term) -> Term:
        """An index counted from the end if negative."""
        known = value_of(index)
        if known is not None:
            return index if known >= 0 else length + index
        if Order(self.now.facts).nonnegative(index):
            return index
        return ite(compare("<", index, num(0)), length + index, index)

    def element(self, value: Val, index: Term) -> Val:
        base = self.indexable(value)
        item = self.theory.at(base.term, self.position(index, self.theory.length(base.term)))
        if base.ty == STR:
            return self.values.character(item)
        elem = element(base.ty)
        assert elem is not None
        return Val(item, elem)

    def in_range(self, value: Val, index: Term) -> Term:
        length = self.theory.length(self.indexable(value).term)
        return and_((num(0) - length <= index, index < length))

    def check_place(self, place: ir.Place, asserts: bool, span: Span, stored: bool = False) -> None:
        """The obligations of the subscripts in a place. Storing at a new key of a dictionary is allowed."""
        value = self.root(place.root)
        for i, projection in enumerate(place.path):
            if isinstance(projection, ir.At) and not (stored and i == len(place.path) - 1 and self.mapping(value) is not None):
                assert projection.index is not None
                self.check_subscript(value, self.value(projection.index), asserts, span)
            value = self.project(value, projection)

    def reached(self, place: ir.Place) -> None:
        """A name still refers to this place, so its subscripts have their elements."""
        value = self.root(place.root)
        for projection in place.path:
            if isinstance(projection, ir.At):
                assert projection.index is not None
                self.assume(self.has_element(value, self.value(projection.index)))
            value = self.project(value, projection)

    def update(self, place: ir.Place, new: Val) -> None:
        self.write(place, new)
        self.uphold(place)

    def write(self, place: ir.Place, new: Val) -> None:
        name = place.root
        old = self.root(name)
        value = self.named(name, self.replaced(old, place.path, new))
        self.store(name, value)

    # --- objects ------------------------------------------------------------------------------------------------

    def uphold(self, place: ir.Place) -> None:
        """After a change: the fields on the way still conform to their annotations, and the objects to their invariants.

        A method that changes its own object can break the invariants of that object for a while.
        """
        if self.pure:
            return
        refinements = self.context.refinements
        value = self.root(place.root)
        passed: list[Val] = []
        for projection in place.path:
            passed.append(value)
            inner = self.project(value, projection)
            if isinstance(projection, ir.Field):
                for test, part in self.values.cases(value):
                    annotation = refinements.field_annotations(part.ty.name).get(projection.name) if isinstance(part.ty, Record) else None
                    if annotation is not None and refinements.is_refined(annotation):
                        claim = refinements.stated(annotation, self.values.field(part, projection.name))
                        self.prove("refinement", implies(test, claim), self.where, f"{projection.name}: {self.context.shown(annotation)}")
            value = inner
        for i, value in reversed([*enumerate(passed)]):
            if i > 0 or self.owner is None or place.root != self.owner.name:
                self.conform(value, self.where)

    def conform(self, value: Val, span: Span, same: Collection[str] = (), before: Function | None = None, broken: Collection[str] = ()) -> None:
        """The obligation that the invariants of an object hold, or those above one of them, except the ones that are `broken`.

        `same`: fields that are as they were when all invariants held.
        """
        for name, claim, parts in self.context.refinements.invariants(value, same, before) if not self.pure else ():
            if name not in broken and not all(c in self.now.facts for c in conjuncts(claim)):
                self.prove("class invariant", claim, span, name, parts)

    def intact(self, value: Val, span: Span) -> None:
        """The obligation to restore the invariants of an object before anything else gets it as a whole."""
        if self.owner is not None and self.owner.ty in members(value.ty):
            self.conform(value, span)

    def intact_owner(self, span: Span, broken: Collection[str] = ()) -> None:
        if self.owner is not None and self.owner.mode == "mut" and not self.pure:
            same = self.context.unchanged(self.function).get(self.owner.name, ()) if not self.inside else ()
            self.conform(self.root(self.owner.name), span, same, broken=broken)

    def replaced(self, value: Val, path: tuple[ir.Projection, ...], new: Val) -> Val:
        if not path:
            return self.values.coerce(new, value.ty)
        first, *rest = path
        if isinstance(value.ty, Union):
            cases = [(test, self.replaced(part, path, new) if self.reaches(part.ty, first) else part)
                     for test, part in self.values.cases(value)]
            return self.values.choose(cases, value.ty)
        if isinstance(first, ir.Field) and isinstance(value.ty, Record):
            fields = self.context.module.records[value.ty.name].fields
            parts = [self.values.field(value, f.name) for f in fields]
            changed = next(i for i, f in enumerate(fields) if f.name == first.name)
            parts[changed] = self.replaced(parts[changed], tuple(rest), new)
            return Val(self.theory.new(value.term.sort, [p.term for p in parts]), value.ty)
        if isinstance(first, ir.Item) and isinstance(value.ty, TupleFix):
            parts = [self.values.component(value, i) for i in range(len(value.ty.items))]
            parts[first.index] = self.replaced(parts[first.index], tuple(rest), new)
            return self.values.tuple(parts)
        if isinstance(first, ir.At) and isinstance(value.ty, ListOf) and first.index is not None:
            index = self.position(self.integer(first.index), self.theory.length(value.term))
            inner = self.replaced(Val(self.theory.at(value.term, index), value.ty.elem), tuple(rest), new)
            return Val(self.theory.update(value.term, index, inner.term), value.ty)
        if isinstance(first, ir.At) and isinstance(value.ty, DictOf) and first.index is not None:
            key = self.key(value, self.value(first.index))
            inner = self.replaced(self.entry_of(value, key), tuple(rest), new)
            return Val(self.theory.on("set", value.term, key, inner.term), value.ty)
        raise Unsupported(f"changing a part of `{show(value.ty)}`")

    def reaches(self, ty: Ty, projection: ir.Projection) -> bool:
        """Whether a value of this type can have the part. The checker has excluded the other members of a union."""
        match projection:
            case ir.Field(name):
                return isinstance(ty, Record) and self.context.module.records[ty.name].field_type(name) is not None
            case ir.Item(index):
                return isinstance(ty, TupleFix) and index < len(ty.items)
            case ir.At():
                return isinstance(ty, (ListOf, DictOf))

    def separate(self, args: Sequence[ir.Arg], span: Span) -> None:
        """The obligation that rule S503 leaves: borrowed places with unknown indices do not overlap."""
        uses = [*ir.borrowed(args)]
        for i, first in enumerate(uses):
            for second in uses[i + 1:]:
                if "mut" in (first.mode, second.mode) and first.place.root == second.place.root:
                    self.prove("disjoint", self.apart(first.place, second.place), span, self.context.source(span))

    def apart(self, first: ir.Place, second: ir.Place) -> Term:
        value = self.root(first.root)
        differences: list[Term] = []
        for a, b in zip(first.path, second.path, strict=False):
            if isinstance(a, ir.At) or isinstance(b, ir.At):            # a fixed tuple can have an index of either kind
                left, right = (self.selected(value, p) for p in (a, b))
                differences.append(not_(eq(left, right)))
                a = b if isinstance(b, ir.Item) else a
            elif a != b:
                return TRUE
            value = self.project(value, a)
        return or_(differences)

    def selected(self, value: Val, projection: ir.Projection) -> Term:
        """The location of the element that a projection selects."""
        if isinstance(projection, ir.Item):
            return num(projection.index)
        assert isinstance(projection, ir.At) and projection.index is not None
        return self.location(value, self.value(projection.index))

    # --- iterators ----------------------------------------------------------------------------------------------

    def view(self, source: ir.Iterator) -> View:
        match source:
            case ir.Elements(of, "elements"):
                return self.view_of(self.value(of))
            case ir.Range(args):
                return self.view_of_range([self.integer(a) for a in args])
            case ir.Enumerate(inner, start):
                view, first = self.view(inner), self.integer(start)
                numbers = View(view.count, lambda i: Val(first + i, INT), lambda: self.theory.range(first, first + view.count),
                               lambda raw: Val(raw, INT))
                return self.paired([numbers, view])
            case ir.Zip(sources):
                return self.paired([self.view(s) for s in sources])
            case ir.Reversed(inner):
                view = self.view(inner)
                return View(view.count, lambda i: view.item(view.count - 1 - i),
                            lambda: self.theory.on("reversed", view.whole()), view.wrap)
            case ir.Elements(of, what):
                table = self.mapping(self.value(of))
                assert table is not None
                keys, values = (self.view_of(column) for column in self.values.columns(table))
                return keys if what == "keys" else values if what == "values" else self.paired([keys, values])
            case ir.Everything():
                raise Unsupported("the values of a type as a sequence")

    def set_source(self, source: ir.Iterator) -> Val | None:
        """The set that an iterator goes through, if it is one. Its order cannot matter, so no index is needed."""
        value = self.value(source.of) if isinstance(source, ir.Elements) and source.what == "elements" else None
        return value if value is not None and isinstance(value.ty, SetOf) else None

    def member(self, container: Val, x: Term) -> Val:
        assert isinstance(container.ty, SetOf)
        return Val(x, container.ty.elem)

    def view_of(self, value: Val) -> View:
        base = self.indexable(value)
        elem = element(base.ty)
        assert elem is not None

        def wrap(raw: Term) -> Val:
            return self.values.character(raw) if base.ty == STR else Val(raw, elem)

        return View(self.theory.length(base.term), lambda i: wrap(self.theory.at(base.term, i)), lambda: base.term, wrap)

    def view_of_range(self, args: Sequence[Term]) -> View:
        low, high = (num(0), args[0]) if len(args) == 1 else (args[0], args[1])
        if len(args) == 3 and args[2] != num(1):
            return self.view_with_step(low, high, args[2])
        count = high - low if Order(self.now.facts).at_most(low, high) else ite(low <= high, high - low, num(0))
        return View(count, lambda i: Val(low + i, INT), lambda: self.theory.range(low, high), lambda raw: Val(raw, INT))

    def view_with_step(self, low: Term, high: Term, step: Term) -> View:
        def rounds(distance: Term, stride: Term) -> Term:
            quotient, _ = self.theory.division(distance - 1, stride)
            return ite(num(0) < distance, quotient + 1, num(0))

        known = value_of(step)
        up, down = rounds(high - low, step), rounds(low - high, num(0) - step)
        count = ite(num(0) < step, up, down) if known is None else up if known > 0 else down

        def item(i: Term) -> Val:
            return Val(low + mul(step, i), INT)

        return View(count, item, lambda: self.listed(count, item), lambda raw: Val(raw, INT))

    def listed(self, count: Term, item: Callable[[Term], Val]) -> Term:
        """`[item(i) for i in range(count)]`"""
        numbers = View(count, lambda i: Val(i, INT), lambda: self.theory.range(num(0), count), lambda raw: Val(raw, INT))
        return self.collect(numbers, lambda i: (TRUE, item(i.term)), None).term

    def paired(self, views: Sequence[View]) -> View:
        def item(i: Term) -> Val:
            return self.values.tuple([view.item(i) for view in views])

        def wrap(raw: Term) -> Val:
            parts = [view.wrap(self.theory.part(raw, i)) for i, view in enumerate(views)]
            if all(p.term == self.theory.part(raw, i) for i, p in enumerate(parts)):
                return Val(raw, TupleFix(tuple(p.ty for p in parts)))
            return self.values.tuple(parts)

        count = views[0].count
        if len(views) != 2:
            return View(count, item, lambda: self.listed(count, item), lambda raw: Val(raw, TupleFix(tuple(v.item(num(0)).ty for v in views))))
        first, second = views
        return View(count, item, lambda: self.theory.paired(first.whole(), second.whole()), wrap)

    def check_iterator(self, source: ir.Iterator, span: Span) -> None:
        """The obligations of an iterator: `zip` with `strict=True` needs equal lengths."""
        if isinstance(source, ir.Zip):
            counts = [self.view(s).count for s in source.sources]
            self.prove("equal lengths", and_(eq(counts[0], c) for c in counts[1:]), span, self.context.source(span))
        inner = source.sources if isinstance(source, ir.Zip) else \
            (source.source,) if isinstance(source, (ir.Enumerate, ir.Reversed)) else ()
        for part in inner:
            self.check_iterator(part, span)

    def whole(self, view: View) -> Val:
        """The elements of an iterator as a sequence."""
        return self.collect(view, lambda item: (TRUE, item), None)

    def store(self, name: str, value: Binding) -> None:
        """Bind a variable. Its annotation can demand more of the value than its type."""
        self.state = self.now.bind(name, value)
        for annotation in self.refined.get(name, ()) if not self.pure else ():
            assert isinstance(value, Val)
            self.prove("refinement", self.context.refinements.stated(annotation, value),
                       self.where, f"{name}: {self.context.shown(annotation)}")

    def bind_target(self, target: ir.Target, value: Val) -> None:
        match target:
            case None:
                pass
            case ir.Bind(name):
                self.store(name, value)
            case _:
                for i, part in enumerate(target):
                    if part is not None:
                        self.bind_target(part, self.project(value, ir.Item(i)))

    # --- comprehensions ---------------------------------------------------------------------------------------------

    def image(self, lazy: Lazy, want: Ty | None = None) -> Val:
        """The sequence or the dictionary that a comprehension builds. `want`: the type of its elements, or its own."""
        comprehension = lazy.comprehension
        table = comprehension.kind == "dict"

        def start(clause: ir.Clause) -> View:
            self.block(clause.before)
            return self.view(clause.source)

        def entries(clause: ir.Clause, rest: Sequence[ir.Clause]) -> Callable[[Val], tuple[Term, Val]]:
            def make(item: Val) -> tuple[Term, Val]:
                self.bind_target(clause.target, item)
                condition = self.conditions(clause)
                if rest:
                    return condition, sequence(rest)
                self.block(comprehension.body)
                parts = [self.value(p) for p in comprehension.parts]
                return condition, self.values.tuple(parts) if table else parts[0]
            return make

        def sequence(clauses_: Sequence[ir.Clause]) -> Val:
            first, *rest = clauses_
            made = self.collect(start(first), entries(first, rest), None if rest or table else want)
            if not rest:
                return made
            assert isinstance(made.ty, ListOf)
            return Val(self.theory.flat(made.term), made.ty.elem)

        with self.aside(replace(self.now, env=lazy.env), pure=True):
            if not table:
                return sequence(comprehension.clauses)
            pairs = want if isinstance(want, DictOf) else None
            first, *rest = comprehension.clauses
            if not rest:
                return self.tabulate(start(first), entries(first, rest), pairs)
            return self.tabulate(self.view_of(sequence(comprehension.clauses)), lambda pair: (TRUE, pair), pairs)

    def conditions(self, clause: ir.Clause) -> Term:
        found: list[Term] = []
        for before, condition in clause.conditions:
            self.block(before)
            test = self.truth(condition)
            found.append(test)
            self.state = self.now.branch(test) or self.now.knowing(FALSE)
        return and_(found)

    def collect(self, view: View, make: Callable[[Val], tuple[Term, Val]], want: Ty | None) -> Val:
        """`[e for x in view if p]`, where `make` gives `p` and `e` for an element."""
        raw, x, condition, item = self.each(view, make)
        if want is not None:
            item = self.values.coerce(item, want)
        raw, x, (condition, part) = self.theory.by_columns(raw, x, (condition, item.term))
        item = Val(part, item.ty)
        ty = ListOf(item.ty)
        if condition == TRUE and item.term == x:
            return Val(raw, ty)
        found = self.context.image(raw, x, condition, (item.term,), self.theory.sort(ty))
        columns = self.theory.columns_of(raw)
        if columns is not None:
            self.context.follows_table(found.op, columns[0].sort, "keys" if raw == columns[1] else "values" if raw == columns[2] else "pairs")
        return Val(found, ty)

    def tabulate(self, view: View, make: Callable[[Val], tuple[Term, Val]], want: DictOf | None) -> Val:
        """`{k: v for x in view if p}`, where `make` gives `p` and `(k, v)` for an element."""
        raw, x, condition, pair = self.each(view, make)
        key, value = (self.values.component(pair, i) for i in range(2))
        ty = want or DictOf(key.ty, value.ty)
        parts = self.values.coerce(key, ty.key).term, self.values.coerce(value, ty.value).term
        raw, x, (condition, *made) = self.theory.by_columns(raw, x, (condition, *parts))
        columns = self.theory.columns_of(raw)
        if columns is None or raw == columns[2] or made[0] != self.theory.columns_at(columns, raw, x)[0]:
            return Val(self.context.image(raw, x, condition, made, self.theory.sort(ty)), ty)
        if condition == TRUE and tuple(made) == self.theory.columns_at(columns, raw, x) and columns[0].sort == self.theory.sort(ty):
            return Val(columns[0], ty)                          # every key with its value
        found = self.context.image(raw, x, condition, made, self.theory.sort(ty))
        self.context.keeps_order(found.op, columns[0].sort, pairs=raw != columns[1])
        return Val(found, ty)

    def each(self, view: View, make: Callable[[Val], tuple[Term, Val]]) -> tuple[Term, Term, Term, Val]:
        """The elements of an iterator, a variable for one of them, and what `make` gives for it."""
        raw = view.whole()
        self.depth += 1
        x = var(f"x@{self.scope}{self.depth}", self.theory.elements[raw.sort])
        with self.aside(self.now, pure=True):
            condition, item = make(view.wrap(x))
        self.depth -= 1
        return raw, x, condition, item

    def quantified(self, kind: Literal["forall", "exists"], lazy: Lazy) -> Term:
        """`all(...)` or `any(...)` over a comprehension."""
        comprehension = lazy.comprehension
        bound: list[Term] = []
        guards: list[Term] = []

        def limit(*facts: Term) -> None:
            guards.extend(facts)
            self.assume(*facts)

        def clause(rest: Sequence[ir.Clause]) -> Term:
            if not rest:
                self.block(comprehension.body)
                return self.truth(comprehension.parts[0])
            first, *others = rest
            self.block(first.before)
            self.depth += 1
            k = var(f"k@{self.scope}{self.depth}", "Int")
            members_of = self.set_source(first.source)
            if members_of is not None:
                k = var(f"k@{self.scope}{self.depth}", self.theory.sets[members_of.term.sort])
            if isinstance(first.source, ir.Everything):
                k = var(f"k@{self.scope}{self.depth}", self.theory.sort(first.source.ty))
            bound.append(k)
            if isinstance(first.source, ir.Everything):
                item = Val(k, first.source.ty)
                limit(self.context.refinements.of_type(item))
            elif members_of is not None:
                item = self.member(members_of, k)
                limit(self.theory.on("in", members_of.term, k))
            elif isinstance(first.source, ir.Range) and len(first.source.args) < 3:
                args = [self.integer(a) for a in first.source.args]
                low, high = (num(0), args[0]) if len(args) == 1 else args
                limit(low <= k, k < high)
                item = Val(k, INT)
            else:
                view = self.view(first.source)
                limit(num(0) <= k, k < view.count)
                item = view.item(k)
            self.bind_target(first.target, item)
            guards.append(self.conditions(first))
            result = clause(others)
            self.depth -= 1
            return result

        with self.aside(replace(self.now, env=lazy.env), pure=True):
            body = clause(comprehension.clauses)
            guard = and_(guards)
        inner = implies(guard, body) if kind == "forall" else and_((guard, body))
        return self.quantify(kind, bound, inner)

    def quantify(self, kind: Literal["forall", "exists"], bound: Sequence[Term], body: Term) -> Term:
        """A quantifier with patterns. If it has none because it uses only `s[c + x]`, it ranges over `c + x` instead."""
        body = apart(body, bound)
        patterns = self.triggers(bound, body)
        for x in bound if not patterns else ():
            body = self.shifted(x, frozenset(bound), body)
        return quantify(kind, bound, body, patterns or self.triggers(bound, body))

    def shifted(self, x: Term, bound: frozenset[Term], body: Term) -> Term:
        """The body for another `x`, one that is by itself the index of an element. All integers are still covered."""
        indices = [t.args[1] for t in subterms([rewrite(body, usual)]) if t.op.startswith("at.") and x in variables(t.args[1])]
        outside = frozenset(variables(body)) - bound
        new = var("shifted", "Int")
        for index in () if x in indices else indices:
            found = offset(index, x)
            if found is not None and outside >= frozenset(variables(found[1])):
                sign, rest = found
                old = new - rest if sign == 1 else rest - new
                return substitute(rewrite(body, lambda t: new if t == index else old if t == x else None), {new: x})
        return body

    def triggers(self, bound: Sequence[Term], body: Term) -> list[tuple[Term, ...]]:
        """Patterns: applications of declared functions that together contain every bound variable."""
        wanted = frozenset(bound)
        free = frozenset(variables(body))                       # and not those of a quantifier inside
        candidates: list[tuple[Term, frozenset[Term]]] = []
        for term in subterms([rewrite(body, usual)]):
            if term.op not in self.theory.functions or term.sort == BOOL_SORT and term.op.startswith("equal."):
                continue
            inside = frozenset(variables(term)) & wanted
            if inside and free.issuperset(variables(term)) and all(t.op in self.theory.functions or t.kind == "var" or not frozenset(variables(t)) & wanted
                              for t in subterms([term])):
                candidates.append((term, inside))
        candidates.sort(key=lambda c: (len(list(subterms([c[0]]))), repr(c[0])))
        single = [t for t, inside in candidates if inside == wanted]
        if single:
            smallest = [t for t in single if not any(o != t and o in set(subterms([t])) for o in single)]
            return [(t,) for t in smallest]
        chosen: list[Term] = []
        missing = set(wanted)
        for term, inside in candidates:
            if inside & missing:
                chosen.append(term)
                missing -= inside
        return [] if missing else [tuple(chosen)]

    def check_comprehension(self, comprehension: ir.Comprehension, span: Span, use: Callable[[], None] | None = None) -> None:
        """The body must be defined for an arbitrary element, and what `use` proves about it must hold."""
        if self.pure:
            return

        def clause(rest: Sequence[ir.Clause]) -> None:
            if not rest:
                self.block(comprehension.body)
                if use is not None:
                    use()
                return
            first, *others = rest
            self.block(first.before)
            self.check_iterator(first.source, span)
            members_of = self.set_source(first.source)
            if members_of is not None:
                x = self.context.fresh("x", self.theory.sets[members_of.term.sort])
                self.assume(self.theory.on("in", members_of.term, x))
                item = self.member(members_of, x)
            elif isinstance(first.source, ir.Everything):
                item = self.fresh("x", first.source.ty)
            else:
                view = self.view(first.source)
                k = self.context.fresh("k", "Int")
                self.assume(num(0) <= k, k < view.count)
                item = view.item(k)
            self.assume(self.context.refinements.of_type(item))
            self.bind_target(first.target, item)
            for before, condition in first.conditions:
                self.block(before)
                self.state = self.now.branch(self.truth(condition))
                if self.state is None:
                    return
            clause(others)

        with self.aside(self.now, pure=False):
            clause(comprehension.clauses)

    # --- specifications ------------------------------------------------------------------------------------------------

    def formula(self, formula: ir.Formula, env: Mapping[str, Binding], entry: Mapping[str, Binding] | None = None) -> Term:
        """The meaning of a specification expression in `env`. `old(...)` refers to `entry`."""
        return self.meaning(formula, env, entry).term

    def meaning(self, formula: ir.Formula, env: Mapping[str, Binding], entry: Mapping[str, Binding] | None = None) -> Val:
        saved, self.entry = self.entry, self.entry if entry is None else entry
        with self.aside(State(env, self.now.facts), pure=True):
            self.block(formula.before)
            result = self.value(formula.arg)
        self.entry = saved
        return result

    def defined(self, formula: ir.Formula, env: Mapping[str, Binding]) -> None:
        """Goals for the operations inside a specification expression."""
        if not self.pure:
            with self.aside(State(env, self.now.facts), pure=False):
                self.block(formula.before)

    def rely(self, formula: ir.Formula, env: Mapping[str, Binding], entry: Mapping[str, Binding]) -> None:
        """Assume a promise. It was proved together with the subscripts in it, so their keys and indices exist."""
        if not self.pure:
            count, known, saved, notes = len(self.goals), len(self.now.facts), self.entry, self.context.known
            self.entry, self.context.known = entry, None
            with self.aside(State(env, self.now.facts), pure=False), suppress(Unsupported):
                self.block(formula.before)
            self.entry, self.context.known = saved, notes
            found = self.goals[count:]
            del self.goals[count:]
            self.assume(*(implies(and_(g.facts[known:]), g.claim) for g in found if g.kind in ("no KeyError", "no IndexError")))
        self.assume(self.formula(formula, env, entry))

    def establish(self, kind: str, formula: ir.Formula, env: Mapping[str, Binding]) -> None:
        self.defined(formula, env)
        parts = [self.context.lowerer.formula(p, formula.names) for p in formula.parts] if self.context.known is not None else []
        self.prove(kind, self.formula(formula, env), formula.span, formula.text, [(p.text, self.formula(p, env)) for p in parts])

    # --- right-hand sides -------------------------------------------------------------------------------------------------

    def evaluate(self, value: ir.Value, ty: Ty, span: Span) -> Binding:
        match value:
            case ir.Load(arg):
                return self.binding(arg)
            case ir.Op():
                return self.operation(value, ty, span)
            case ir.Call(function, args, asserts):
                return self.call(function, args, asserts, span)
            case ir.Each() | ir.Gather():
                return self.gather(value, span)
            case ir.Build(kind, args):
                return self.build(kind, [self.value(a) for a in args], ty, span)
            case ir.Comprehension():
                self.check_comprehension(value, span)
                return Lazy(value, self.now.env)
            case ir.Old(before, arg):
                with self.aside(replace(self.now, env={**self.now.env, **self.entry}), self.pure):
                    self.block(before)
                    return self.binding(arg)
            case ir.CallValue(name, args):
                given = [self.value(a) for a in args]
                for each in given:
                    self.intact(each, span)
                returned = self.context.arrows.apply(self.root(name), given)
                if not self.pure:
                    self.assume(self.context.refinements.of_type(returned))
                return returned

    def build(self, kind: str, args: Sequence[Val], ty: Ty, span: Span) -> Val:
        if kind == "tuple":
            wanted = next((m for m in members(ty) if isinstance(m, TupleOf)), None)
            made = self.values.tuple(args) if args else Val(self.theory.nil(self.theory.sort(TupleOf(INT))), TupleOf(NEVER))
            return made if wanted is None or isinstance(wanted.elem, Unknown) else self.values.coerce(made, wanted)
        if kind == "list":
            wanted_list = next((m for m in members(ty) if isinstance(m, ListOf)), None)
            if wanted_list is None:
                raise Unsupported("a list of unknown type")
            return self.values.sequence([self.values.coerce(a, wanted_list.elem) for a in args], wanted_list)
        if kind == "dict":
            wanted_dict = next((m for m in members(ty) if isinstance(m, DictOf)), None)
            if wanted_dict is None:
                raise Unsupported("a dictionary of unknown type")
            return self.values.dictionary(args[::2], args[1::2], wanted_dict)
        if kind == "set":
            wanted_set = next((m for m in members(ty) if isinstance(m, SetOf)), None)
            if wanted_set is None:
                raise Unsupported("a set of unknown type")
            return self.values.set(args, wanted_set)
        fields = self.context.module.records[kind].fields
        parts = [self.values.coerce(a, f.ty) for f, a in zip(fields, args, strict=True)]
        self.refined_fields(kind, fields, parts, span)
        record = self.context.module.records[kind].ty
        made = Val(self.theory.new(self.theory.sort(record), [p.term for p in parts]), record)
        self.conform(made, span)
        return made

    def refined_fields(self, cls: str, fields: Sequence[ParamInfo], parts: Sequence[Val], span: Span) -> None:
        """The obligation that a new object conforms to the annotations of its fields."""
        annotations = self.context.refinements.field_annotations(cls)
        for field, part in zip(fields, parts, strict=False):
            self.prove("refinement", self.context.refinements.stated(annotations[field.name], part), span,
                       f"{field.name}: {self.context.shown(annotations[field.name])}")

    # --- calls --------------------------------------------------------------------------------------------------------------

    def call(self, name: str, args: Sequence[ir.Arg], asserts: bool, span: Span, unused: bool = False) -> Val:
        fn = self.context.functions[name]
        if self.pure and (fn.procedure or fn.lemma):
            raise Unsupported(f"a call of `{name}` in a definition")
        self.separate(args, span)
        given = {p.name: self.argument(a, p.ty) for p, a in zip(fn.params, args, strict=True)}
        if name in self.parts and not self.pure and self.is_own(args[0], fn.params[0].mode):
            return self.in_place(fn, given, _changed(fn, args), asserts, span)
        self.admit(fn, given, span)
        result = self.outcome(fn, given, _changed(fn, args), self.passed(fn, args), asserts, span, follow=self.follows(fn))
        if unused and not fn.procedure and not fn.lemma:            # its axioms need a term with the result
            for clause in self.context.contract(name).ensures:
                self.promise(fn, clause, {**given, RESULT: result}, given, span)
        return result

    def is_own(self, arg: ir.Arg, mode: str) -> bool:
        """Whether an argument is the object of the method that is executed, which has to let it be changed for `mut`."""
        this = self.context.functions[self.function].params[0]
        return isinstance(arg, ir.Use) and arg.place == ir.Place(this.name) and this.mode in (mode, "mut")

    def in_place(self, fn: Function, given: Mapping[str, Val], changed: Sequence[tuple[ir.Place, str]], asserts: bool, span: Span) -> Val:
        """Execute the body of a helper as a part of this function, with its goals. Nothing is assumed about the invariants of the object."""
        self.admit(fn, given, span, fn.params[1:])
        before, text, known = self.now, self.context.source(span), len(self.goals)
        inner = Executor(self.context, fn.name)
        inner.goals, inner.assumed, inner.nested, inner.parts, inner.broken = self.goals, self.assumed, self.nested, self.parts, self.broken
        inner.owner, inner.inside = fn.params[0], True
        inner.entry, inner.state = given, State(given, before.facts, before.path)
        inner.allow(fn)
        inner.catching += self.catching if not asserts else []
        with inner.sink() as exits:
            inner.block(self.context.lowerer.function(fn).body)
        if inner.reachable:
            exits.append(Exit("return", inner.now, self.values.constant(None)))
        ends: list[State] = []
        for exit_ in exits:
            inner.state = exit_.state
            after = {name: inner.root(name) for _, name in changed}
            self.state = replace(exit_.state, env=before.env)
            for clause in self.context.contract(fn.name).raises:
                raised = self.context.raise_condition(self, fn.name, clause, given)
                self.assume(raised if exit_.exception == clause.exception else not_(raised))
            for place, name in changed:
                self.update(place, after[name])
            if exit_.kind == "return":
                result = self.values.coerce(exit_.value, fn.result) if exit_.value is not None else self.values.constant(None)
                self.prove("refinement", self.context.refinements.stated(fn.node.returns, result), span, "the returned value")
                if not fn.procedure:                # a term says what it is wherever the facts of this state are not known, as in `old(...)`
                    call = Val(self.context.apply(fn.name, [given[p.name].term for p in fn.params]), fn.result)
                    self.assume(eq(call.term, result.term))
                    result = call
                ends.append(self.now.bind("%made", result))
            elif not asserts and (exit_.exception in self.passing or any(exit_.exception in c for c in self.catching)):
                self.leave("raise", exit_.value, exit_.exception)
            else:
                self.prove(f"no {exit_.exception}", FALSE, span, text)
        for i, goal in enumerate(self.goals[known:], known):
            if goal.span != span:
                self.goals[i] = replace(goal, text=f"{goal.text}, in {text}")
        self.state = self.merge(ends, before) or before.knowing(FALSE)
        found = self.now.env.get("%made")
        self.state = self.now.without(("%made",))
        if not isinstance(found, Val):
            return self.fresh(fn.name, fn.result)
        return self.named(fn.name, found) if fn.procedure else found

    def admit(self, fn: Function, given: Mapping[str, Val], span: Span, params: Sequence[ParamInfo] | None = None) -> None:
        """What a caller owes for these arguments. `params`: only for some of them."""
        name, text = fn.name, self.context.source(span)
        for param in fn.params if params is None else params:
            self.prove("refinement", self.context.parameter_statement(fn, param.name, given[param.name]), span, text)
            if fn.invariant:
                self.conform(given[param.name], span, before=fn)
            elif not self.pure:
                self.intact(given[param.name], span)
                self.assume(self.context.refinements.of_type(given[param.name]))
        if not self.pure:
            for clause in self.context.contract(name).requires:
                self.prove("precondition", self.formula(clause, given, given), span, f"{fn.origin or name} requires {clause.text}")
            self.check_decrease(name, given, span, text)

    def changes(self, fn: Function, given: Mapping[str, Val]) -> dict[str, Val]:
        """The arguments after a call: something is known about the changed ones only from the contract."""
        after = dict(given)
        for param in fn.params:
            if param.mode == "mut":
                after[param.name] = self.unknown(param.name, param.ty)
                self.assume(self.context.parameter_condition(fn, param.name, after[param.name]))
                if isinstance(param.ty, Union):                 # an object never gets another class
                    for (was, _), (now, _) in zip(self.values.cases(given[param.name]), self.values.cases(after[param.name]), strict=True):
                        self.assume(implies(was, now))
        for param, changed in zip(fn.params, self.context.changes(fn.name), strict=True):
            if param.mode == "mut":
                self.assume(self.same(given[param.name], after[param.name], self.context.fields(param.ty) - changed))
        return after

    def same(self, old: Val, new: Val, names: Iterable[str]) -> Term:
        """That these fields of an object have not changed."""
        return and_(eq(self.values.field(new, n).term, self.values.field(old, n).term) for n in sorted(names))

    def outcome(self, fn: Function, given: Mapping[str, Val], changed: Sequence[tuple[ir.Place, str]], passed: Sequence[tuple[str, str]],
                asserts: bool, span: Span, follow: bool = False) -> Val:
        """The exits of a call, and its result."""
        name = fn.name
        made = self.segments(fn, passed) if passed else {}
        after = {**self.changes(fn, given), **made}
        deep = self.context.deep
        returned = self.fresh(name, fn.result) if follow and (
            fn.procedure and (deep or not self.context.contract(name).ensures) or deep and has_loop(fn)) else None
        errors = {e: self.unknown("error", Exc(e)) for e in fn.escapes} if follow and not self.pure else {}
        if follow:
            self.follow(fn, given, after, returned, errors)
        if not self.pure:
            self.raised(name, given, after, errors, changed, asserts, span, self.context.source(span),
                        lambda: self.remember(fn, given, passed, made, None))
        if not fn.procedure and not fn.lemma:
            terms = [given[p.name].term for p in fn.params]
            result = Val(self.context.apply(name, terms, self.unfolding.get(name, UNFOLDINGS)), fn.result)
            if returned is not None:
                self.assume(eq(result.term, returned.term))
        else:
            result = self.unknown(name, fn.result) if returned is None else returned
            self.assume(self.context.result_condition(fn, result))
            env = {**after, RESULT: result}
            for clause in self.context.contract(name).ensures:
                self.promise(fn, clause, env, given, span)
        for place, changed_name in changed:
            self.update(place, after[changed_name])
        if passed:
            self.remember(fn, given, passed, made, result)
        return result

    def promise(self, fn: Function, clause: ir.Formula, env: Mapping[str, Binding], given: Mapping[str, Val], span: Span) -> None:
        self.rely(clause, env, given)
        if self.context.known is not None:
            self.note(self.formula(clause, env, given), span, in_call(self.context.source(span), fn, clause), "call")

    def follows(self, fn: Function) -> bool:
        """Whether callers look at the body of a function: to know what it changes, if its contract does not say that, or when it
        raises an exception that its contract does not declare. A second attempt also looks at loops, and at bodies with a contract.
        """
        if self.pure or fn.effect or fn.trusted or fn.lemma or fn.is_async or self.nested >= NESTED \
                or self.context.recursive(self.function, fn.name) or self.context.recursive(fn.name, fn.name):
            return False
        if self.context.deep:
            return fn.procedure or bool(self.context.contract(fn.name).raises) or has_loop(fn)
        return (fn.procedure and not self.context.contract(fn.name).ensures or bool(fn.escapes)) and not has_loop(fn)

    def follow(self, fn: Function, given: Mapping[str, Val], after: Mapping[str, Val], result: Val | None, errors: Mapping[str, Val]) -> None:
        """Execute the body of a function to find out how a call of it ends. Its goals are the ones of its own proof.

        Without `result`, only when it raises an exception that its contract does not declare. `errors`: those exceptions.
        """
        implied = set(self.context.implied)
        inner = Executor(self.context, fn.name)
        inner.nested = self.nested + 1
        inner.entry, inner.state = given, State(given, self.now.facts)
        inner.allow(fn)
        try:
            with inner.sink() as exits:
                inner.block(self.context.lowerer.function(fn).body)
            if inner.reachable:
                exits.append(Exit("return", inner.now, self.values.constant(None)))
            ends = [self.end(fn, given, after, result, errors, inner, e) for e in exits] if len(exits) <= MOST_ENDS else []
        except Unsupported:
            return
        finally:
            self.context.implied.clear()
            self.context.implied.update(implied)
        known = len(self.now.facts)
        ways = [self.context.fresh("way", BOOL_SORT) for _ in ends] if len(ends) > 1 else [TRUE] * len(ends)
        for way, exit_, end in zip(ways, exits, ends):
            for fact in exit_.state.facts[known:]:
                self.assume(fact if fact in self.context.definitions else implies(way, fact))
            self.assume(implies(way, end))
        if ends:
            self.assume(or_(ways))

    def end(self, fn: Function, given: Mapping[str, Val], after: Mapping[str, Val], result: Val | None, errors: Mapping[str, Val],
            inner: Executor, exit_: Exit) -> Term:
        """What one way through the body of a function says about a call."""
        inner.state = exit_.state
        contract = self.context.contract(fn.name)
        mine = [exit_.kind == "raise" and exit_.exception in self.context.raised_as(c) for c in contract.raises]
        parts: list[Term] = []
        for clause, own in zip(contract.raises, mine, strict=True):
            if clause.inferred or clause.condition is None and (result is not None or self.context.deep):       # then it is a name for this: that the exception is raised
                condition = self.context.raise_condition(self, fn.name, clause, given)
                parts.append(condition if own else not_(condition))
        if exit_.kind == "raise" and exit_.exception in errors and exit_.value is not None:
            parts.append(eq(errors[exit_.exception].term, exit_.value.term))
        if result is None:
            return and_(parts)
        if exit_.kind == "return" or any(own and c.then is not None for c, own in zip(contract.raises, mine, strict=True)):
            parts += [eq(after[p.name].term, self.values.coerce(inner.root(p.name), p.ty).term) for p in fn.params if p.mode == "mut"]
        if exit_.kind == "return" and fn.result != NONE:
            assert exit_.value is not None
            parts.append(eq(result.term, self.values.coerce(exit_.value, fn.result).term))
        return and_(parts)

    def allow(self, fn: Function) -> None:
        """The exceptions that may leave a function."""
        self.catching = [frozenset(e for r in self.context.contract(fn.name).raises if not r.inferred for e in self.context.raised_as(r))]
        self.passing = frozenset(fn.escapes)
        self.rule = is_rule(fn.name, fn.node)

    # --- histories of calls, see `history.py` ---------------------------------------------------------------------------------

    def passed(self, fn: Function, args: Sequence[ir.Arg | int]) -> list[tuple[str, str]]:
        """The capabilities of this function that a call gets, and the parameters that stand for them there."""
        found: list[tuple[str, str]] = []
        for param, arg in zip(fn.params, args, strict=True):
            if isinstance(param.ty, Cap):
                if not isinstance(arg, ir.Use) or arg.place.path or arg.place.root not in self.entry:
                    raise Unsupported("a capability that is not a parameter")
                found.append((arg.place.root, param.name))
        return found

    def segments(self, fn: Function, passed: Sequence[tuple[str, str]]) -> dict[str, Val]:
        """The calls that `fn` makes, under the names that its contract has for them. Nothing else is known about them."""
        wanted = dict(self.context.histories(fn.name))
        for own in self.context.histories(self.function).values():
            for same in (replace(own, owner=param) for root, param in passed if root == own.owner):
                wanted[same.name] = same
        return {n: self.unknown(n, h.ty) for n, h in wanted.items()}

    def remember(self, fn: Function, given: Mapping[str, Val], passed: Sequence[tuple[str, str]], made: Mapping[str, Val],
                 result: Val | None) -> None:
        """Add what `fn` called to the histories of this function. `result`: None if it raised."""
        for name, own in self.context.histories(self.function).items():
            params = [p for root, p in passed if root == own.owner]
            if not params or fn.declared and fn.name != own.method.name:
                continue
            if fn.declared:
                self.extend(name, self.event(own, given, result))
            elif len(params) == 1:
                self.extend(name, made[replace(own, owner=params[0]).name])
            else:                                               # the order between them is not known
                self.extend(name, self.unknown(name, own.ty))

    def event(self, own: History, given: Mapping[str, Val], result: Val | None) -> Val:
        """A history with one call."""
        record = own.ty.elem
        args = self.values.tuple([given[p.name] for p in own.method.params[1:]])
        parts = args, self.values.constant(None) if result is None else result, self.values.constant(result is not None)
        fields = self.context.module.records[f"{own.method.name}.Call"].fields
        made = self.theory.new(self.theory.sort(record), [self.values.coerce(v, f.ty).term for f, v in zip(fields, parts, strict=True)])
        return self.values.sequence([Val(made, record)], own.ty)

    def extend(self, name: str, more: Val) -> None:
        before, nothing = self.now.env[name], self.theory.nil(more.term.sort)
        assert isinstance(before, Val)
        if before.term == nothing:
            term = more.term
        elif more.term.op.startswith("append.") and more.term.args[0] == nothing:
            term = self.theory.append(before.term, more.term.args[1])
        else:
            term = self.theory.concat(before.term, more.term)
        self.state = self.now.bind(name, Val(term, before.ty))

    def interleave(self, start: Mapping[str, Binding], names: Iterable[str]) -> None:
        """More calls after the ones in `start`, in an order that is not known."""
        for name in sorted(names):
            before = start[name]
            assert isinstance(before, Val)
            self.state = self.now.bind(name, before)
            self.extend(name, self.unknown(name, before.ty))

    # --- gather -------------------------------------------------------------------------------------------------------------

    def gather(self, value: ir.Each | ir.Gather, span: Span) -> Val:
        """The children run one after the other, each to its own exit. The first exception of all is raised after the last child."""
        def operands(call: ir.Call | ir.Each | ir.Gather) -> Iterator[ir.Arg]:
            match call:
                case ir.Gather(children):
                    for child in children:
                        yield from operands(child.call)
                case ir.Call(args=args):
                    yield from args
                case ir.Each():
                    yield from (a for a in call.args if not isinstance(a, int))
                    yield from call.reads

        def ready(call: ir.Call | ir.Each | ir.Gather, at: Span) -> Iterator[_Child]:
            match call:
                case ir.Gather(children):
                    for child in children:
                        yield from ready(child.call, child.span)
                case ir.Call(function, args):
                    fn = self.context.functions[function]
                    given = {p.name: self.argument(a, p.ty) for p, a in zip(fn.params, args, strict=True)}
                    self.admit(fn, given, at)
                    yield _Child(fn, given, _changed(fn, args), call.asserts, at, self.passed(fn, args))
                case ir.Each():
                    yield self.ready_for_each(call, at)

        def shaped(call: ir.Call | ir.Each | ir.Gather) -> Val:
            return self.values.tuple([shaped(c.call) for c in call.children]) if isinstance(call, ir.Gather) else next(results)

        self.separate([*operands(value)], span)
        children = [*ready(value, span)]
        histories = self.context.histories(self.function)
        touched = [{n for n, h in histories.items() if any(root == h.owner for root, _ in c.passed)} for c in children]
        later = [set[str]().union(*touched[i + 1:]) for i in range(len(children))]
        shared = set[str]().union(*(names if c.elements is not None else names & after for c, names, after in zip(children, touched, later, strict=True)))
        start = self.now.env
        found: list[Val] = []
        for i, child in enumerate(children):
            with self.sink() as exits:
                found.append(self.outcome_for_each(child) if child.elements is not None else
                             self.outcome(child.fn, child.given, child.changed, child.passed, child.asserts, child.span))
            after = self.state
            for exit_ in exits:
                self.state = exit_.state
                for other in children[i + 1:]:
                    self.any_outcome(other)
                self.interleave(start, shared | later[i])
                self.sinks[-1].append(replace(exit_, state=self.now))
            self.state = after
        self.interleave(start, shared)
        results = iter(found)
        return shaped(value)

    def ready_for_each(self, call: ir.Each, span: Span) -> _Child:
        fn = self.context.functions[call.function]
        shared = {p.name: self.argument(a, p.ty) for p, a in zip(fn.params, call.args, strict=True) if not isinstance(a, int)}
        positions = {p.name: a for p, a in zip(fn.params, call.args, strict=True) if isinstance(a, int)}

        def given(element: Val) -> dict[str, Val]:
            parts = {n: element if len(positions) == 1 else self.values.component(element, i) for n, i in positions.items()}
            return {p.name: shared[p.name] if p.name in shared else self.values.coerce(parts[p.name], p.ty) for p in fn.params}

        self.check_comprehension(call.elements, span, lambda: self.admit(fn, given(self.value(call.elements.parts[0])), span))
        return _Child(fn, shared, (), call.asserts, span, self.passed(fn, call.args), self.image(Lazy(call.elements, self.now.env)), given)

    def outcome_for_each(self, child: _Child) -> Val:
        """What a contract says about the calls of one child is not used."""
        fn, elements, contract = child.fn, child.elements, self.context.contract(child.fn.name)
        assert elements is not None and isinstance(elements.ty, ListOf)
        count, element_type = self.theory.length(elements.term), elements.ty.elem

        def one(k: Term) -> Mapping[str, Val]:
            return child.arguments(Val(self.theory.at(elements.term, k), element_type))

        for clause in contract.raises:
            handled = self.handled(clause, child.asserts)
            catching = self.catching
            with self.aside(self.now, pure=False):
                k = self.context.fresh("k", "Int")
                self.assume(num(0) <= k, k < count)
                given = one(k)
                condition = self.context.raise_condition(self, fn.name, clause, given)
                if not handled:
                    self.prove(f"no {clause.exception}", not_(condition), child.span, self.context.source(child.span))
                    continue
                self.catching, self.state = catching, self.now.branch(condition)
                before = self.state
                for exception in handled if before is not None else ():
                    self.state = before
                    error = self.unknown("error", Exc(exception))
                    if clause.then is not None and not mentions(clause.then):
                        self.assume(self.formula(clause.then, {**given, RESULT: error}, given))
                    self.leave("raise", error, exception)
        results = self.unknown("results", ListOf(fn.result))
        self.assume(eq(self.theory.length(results.term), count))
        self.depth += 1
        k = var(f"k@{self.scope}{self.depth}", "Int")
        inside = and_((num(0) <= k, k < count))
        with self.aside(self.now.knowing(inside), pure=True):
            given, result = one(k), Val(self.theory.at(results.term, k), fn.result)
            known = and_((self.context.result_condition(fn, result),
                          *(self.formula(c, {**given, RESULT: result}, given) for c in contract.ensures if not mentions(c)),
                          *(not_(self.context.raise_condition(self, fn.name, c, given)) for c in contract.raises if c.condition is not None)))
        self.depth -= 1
        if known != TRUE:
            self.assume(self.quantify("forall", [k], implies(inside, known)))
        return results

    def any_outcome(self, child: _Child) -> None:
        """A child runs after another one has failed. It returns or raises, and only what it changes matters."""
        if not child.changed:
            return
        fn, given, contract = child.fn, child.given, self.context.contract(child.fn.name)
        after, result = {**self.changes(fn, given), **self.segments(fn, child.passed)}, self.fresh(fn.name, fn.result)
        conditions = [self.context.raise_condition(self, fn.name, c, given) for c in contract.raises]
        ways = [and_((*map(not_, conditions), self.context.result_condition(fn, result),
                      *(self.formula(c, {**after, RESULT: result}, given) for c in contract.ensures)))]
        for clause, condition in zip(contract.raises, conditions, strict=True):
            error = self.fresh("error", Exc(clause.exception))
            ways.append(and_((condition, self.formula(clause.then, {**after, RESULT: error}, given) if clause.then is not None else
                              and_(eq(after[n].term, given[n].term) for _, n in child.changed if not isinstance(after[n].ty, Cap)))))
        self.assume(or_(ways))
        for place, name in child.changed:
            self.update(place, after[name])

    def argument(self, arg: ir.Arg, ty: Ty) -> Val:
        if not isinstance(ty, Fn):
            return self.values.coerce(self.value(arg), ty)
        self.check_function(arg, [self.fresh("arg", p) for p in ty.params])
        return self.function_of(arg, ty.params, ty.result)

    def raised(self, name: str, given: Mapping[str, Val], after: Mapping[str, Val], errors: Mapping[str, Val],
               changed: Sequence[tuple[ir.Place, str]], asserts: bool, span: Span, text: str, remember: Callable[[], None]) -> None:
        """The exits of a call by a declared exception. Afterwards, none of the conditions holds. `errors`: the ones that are known.

        Several conditions can hold at once, and then any of the exceptions can be the one that is raised.
        """
        caught: list[tuple[Raises, Term]] = []
        for clause in self.context.contract(name).raises:
            condition = self.context.raise_condition(self, name, clause, given)
            handled = self.handled(clause, asserts)
            if not handled:
                self.prove(f"no {clause.exception}", not_(condition), span, text)
            caught += [(replace(clause, exception=e), condition) for e in handled]
        before = self.now
        for clause, condition in caught:
            self.state = before.branch(condition)
            if self.state is not None:
                error = errors.get(clause.exception) or self.unknown("error", Exc(clause.exception))
                if clause.then is not None:
                    self.assume(self.formula(clause.then, {**after, RESULT: error}, given))
                for place, param in changed:
                    if clause.then is not None or isinstance(after[param].ty, Cap):
                        self.update(place, after[param])
                remember()
                self.leave("raise", error, clause.exception)
        self.state = before
        for _, condition in caught:
            self.state = self.now.branch(not_(condition)) or self.now.knowing(FALSE)

    def handled(self, clause: Raises, asserts: bool) -> Sequence[str]:
        """What a call can raise because of a clause, if there is a handler for all of it."""
        names = self.context.raised_as(clause)
        if asserts or not all(any(n in c for c in self.catching) or (clause.inferred or self.rule) and n in self.passing for n in names):
            return ()
        return names

    def check_decrease(self, name: str, given: Mapping[str, Val], span: Span, text: str) -> None:
        if name not in self.context.typed.calls.get(self.function, ()):
            raise Unsupported(f"a call of `{name}` that the call graph does not have")      # it could be a recursion
        if not self.context.recursive(self.function, name):
            return
        smaller = self.context.measure(self, name, given)
        if smaller is None or self.measure is None:
            self.missing("termination", span, f"{text}: a recursive function needs `decreases(...)`")
            return
        stated = self.context.contract(self.function).decreases
        self.prove("termination", lexicographic(smaller, self.measure), span,
                   text if stated else f"{text}: no argument gets smaller; say what does with `decreases(...)`")

    # --- operations -----------------------------------------------------------------------------------------------------------

    def operation(self, op: ir.Op, ty: Ty, span: Span) -> Binding:
        first = op.args[0] if op.args else None
        if op.name in ("all", "any"):
            return Val(self.quantifier(op), BOOL)
        if op.name == "trace":
            return self.values.constant(None)
        if op.name == "range step":
            self.succeeds(not_(eq(self.integer(op.args[0]), num(0))), "ValueError", op.asserts, span, self.context.source(span))
            return self.values.constant(None)
        if op.name == "limit":
            holds = and_(implies(test, num(1) <= part.term) for test, part in self.values.cases(self.value(op.args[0])) if part.ty == INT)
            self.prove("limit is at least 1", holds, span, self.context.source(span))
            return self.values.constant(None)
        if op.name == "assume":
            if not self.pure:
                self.assumed.append(span)
                self.note(self.truth(op.args[0]), span, self.context.source(span), "assume")
                self.assume(self.truth(op.args[0]))
            return self.values.constant(None)
        self.separate(op.args, span)
        if op.name in ("sorted", "list.sort", "min", "max"):
            return self.ordered(op, span)
        args = [self.value(a) for a in op.args]
        for arg in op.args:
            if isinstance(arg, ir.Iterate):
                self.check_iterator(arg.source, span)
        if op.name == "isinstance":
            return Val(self.is_instance(args[0], op.names), BOOL)
        if op.name == "same":
            return Val(self.values.equal(args[0], args[1], ordered=True), BOOL)
        if op.name == "is_heap":
            return Val(self.context.arrows.is_heap(self.indexable(args[0])), BOOL)
        if op.name == "clone":
            self.intact(args[0], span)
        count = len(args) - len(op.names)
        keywords = dict(zip(op.names, args[count:], strict=True))
        if isinstance(first, ir.Use) and first.mode == "mut":
            result, new = self.procedure(op, args[0], args[1:count], keywords, span)
            self.update(first.place, new)
            return result
        return self.compute(op, args[:count], keywords, ty, span)

    def ordered(self, op: ir.Op, span: Span) -> Val:
        """`sorted`, `list.sort`, `min` and `max`."""
        count = len(op.args) - len(op.names)
        keywords = dict(zip(op.names, op.args[count:], strict=True))
        key = keywords.pop("key", None)
        args = [self.value(a) for a in op.args[:count]]
        for arg in op.args[:count]:
            if isinstance(arg, ir.Iterate):
                self.check_iterator(arg.source, span)
        if op.name in ("min", "max") and count > 1:
            return self.best_of(op.name, args, key)
        base = self.whole(self.view_of(args[0])) if args[0].ty == STR else self.indexable(args[0])
        elem = element(base.ty)
        assert elem is not None
        size = self.theory.length(base.term)
        if key is not None:
            k = self.context.fresh("k", "Int")
            self.check_function(key, [Val(self.theory.at(base.term, k), elem)], num(0) <= k, k < size)
        given = {n: self.value(a) for n, a in keywords.items()}
        plain = key is None and elem in (INT, STR)
        by = None if plain else self.context.arrows.identity(elem) if key is None else self.function_of(key, [elem])
        if op.name in ("min", "max"):
            result = Val(self.theory.extremum(op.name, base.term) if by is None and elem == INT else
                         self.context.arrows.extremum(op.name, base.term, by or self.context.arrows.identity(elem)), elem)
            return self.or_default(result, num(0) < size, given.get("default"), op.asserts, span)

        def arranged(descending: bool) -> Term:
            if by is not None:
                return self.context.arrows.sorted(base.term, by, descending)
            whole = self.theory.sorted_set(args[0].term) if isinstance(args[0].ty, SetOf) else self.theory.sorted(base.term)
            return self.theory.on("reversed", whole) if descending else whole      # equal elements cannot be told apart

        down = given["reverse"].term if "reverse" in given else FALSE
        term = arranged(down == TRUE) if down in (TRUE, FALSE) else ite(down, arranged(True), arranged(False))
        if op.name == "sorted":
            return Val(term, ListOf(elem))
        first = op.args[0]
        assert isinstance(first, ir.Use)
        self.update(first.place, Val(term, base.ty))
        return self.values.constant(None)

    def best_of(self, name: str, args: Sequence[Val], key: ir.Arg | None) -> Val:
        """`min(a, b)`: the first of the best."""
        want = args[0].ty
        for arg in args[1:]:
            want = joined(want, arg.ty)
        best, *others = [self.values.coerce(a, want) for a in args]
        by: Val | None = None
        if key is not None:
            for arg in (best, *others):
                self.check_function(key, [arg])
            by = self.function_of(key, [want])

        def rank(value: Val) -> Val:
            return value if by is None else self.context.arrows.apply(by, [value])

        for other in others:
            a, b = (other, best) if name == "min" else (best, other)
            best = Val(ite(self.values.less(rank(a), rank(b), True), other.term, best.term), want)
        return best

    def or_default(self, best: Val, filled: Term, default: Val | None, asserts: bool, span: Span) -> Val:
        if default is not None:
            want = joined(best.ty, default.ty)
            return Val(ite(filled, self.values.coerce(best, want).term, self.values.coerce(default, want).term), want)
        self.succeeds(filled, "ValueError", asserts, span, self.context.source(span))
        return best

    def quantifier(self, op: ir.Op) -> Term:
        kind: Literal["forall", "exists"] = "forall" if op.name == "all" else "exists"
        found = self.binding(op.args[0])
        if isinstance(found, Lazy):
            return self.quantified(kind, found)
        view = self.view_of(found)
        self.depth += 1
        k = var(f"k@{self.scope}{self.depth}", "Int")
        self.depth -= 1
        inside, body = and_((num(0) <= k, k < view.count)), view.item(k).term
        inner = implies(inside, body) if kind == "forall" else and_((inside, body))
        return self.quantify(kind, [k], inner)

    def is_instance(self, value: Val, names: Sequence[str]) -> Term:
        return or_(test for test, part in self.values.cases(value) if runtime_class(part.ty) in names)

    def includes(self, item: Val, container: Val) -> Term:
        """`item in container`"""
        if container.ty == STR:
            return self.theory.on("within", self.values.coerce(item, STR).term, container.term)
        table = self.mapping(container)
        base = table or (container if isinstance(container.ty, SetOf) else self.indexable(container))
        inside = "has" if table is not None else "in" if isinstance(base.ty, SetOf) else "contains"
        elem = element(base.ty)
        assert elem is not None
        self.values.require_plain(elem)
        classes = {runtime_class(m) for m in members(elem)}
        return or_(and_((test, self.theory.on(inside, base.term, self.values.coerce(part, elem).term)))
                   for test, part in self.values.cases(item) if runtime_class(part.ty) in classes)

    def compute(self, op: ir.Op, args: list[Val], keywords: dict[str, Val], ty: Ty, span: Span) -> Val:
        """An operation without effects."""
        name, theory, values = op.name, self.theory, self.values
        text = self.context.source(span)

        def integers() -> list[Term]:
            return [values.coerce(a, INT).term for a in args]

        if name in ("set", "frozenset") or args and isinstance(args[0].ty, SetOf) and name in _SET_OPERATIONS:
            return self.set_operation(name, args, ty)
        match name:
            case "add" | "sub" | "mul" if all(a.ty == INT for a in args):
                a, b = integers()
                return Val(a + b if name == "add" else a - b if name == "sub" else mul(a, b), INT)
            case "add":
                want = STR if args[0].ty == STR else joined(self.indexable(args[0]).ty, self.indexable(args[1]).ty)
                left, right = (values.coerce(a, want).term for a in args)
                return Val(theory.concat(left, right), want)
            case "mul":
                return self.repeated(args)
            case "floordiv" | "mod" | "divmod":
                a, b = integers()
                self.succeeds(not_(eq(b, num(0))), "ZeroDivisionError", op.asserts, span, text)
                quotient, remainder = (Val(t, INT) for t in self.theory.division(a, b))
                return quotient if name == "floordiv" else remainder if name == "mod" else values.tuple((quotient, remainder))
            case "pow":
                a, b = integers()
                self.prove("exponent is not negative", num(0) <= b, span, text)
                number, exponent = value_of(a), value_of(b)
                if (number is not None and exponent is not None and exponent >= 0
                        and exponent * number.bit_length() <= MAX_CONSTANT_BITS):
                    return Val(num(number**exponent), INT)
                if (number, exponent) == (10, 4300):
                    return Val(theory.digit_limit(), INT)
                if exponent is None or exponent > MAX_POWER:
                    return Val(theory.opaque("pow", (a, b), "Int"), INT)
                result = num(1)
                for _ in range(exponent):
                    result = mul(result, a)
                return Val(result, INT)
            case "and" | "or" | "xor" if args[0].ty == INT:
                a, b = integers()
                common = bit_and(theory, a, b)
                return Val(common if name == "and" else a + b - common if name == "or" else a + b - mul(num(2), common), INT)
            case "lshift" | "rshift":
                a, b = integers()
                self.prove("shift is not negative", num(0) <= b, span, text)
                factor = power_of_two(theory, b)
                return Val(mul(a, factor) if name == "lshift" else theory.division(a, factor)[0], INT)
            case "invert":
                return Val(num(-1) - integers()[0], INT)
            case "neg" | "pos" | "abs":
                (a,) = integers()
                negated = num(0) - a
                return Val(a if name == "pos" else negated if name == "neg" else ite(num(0) <= a, a, negated), INT)
            case "not":
                return Val(not_(values.coerce(args[0], BOOL).term), BOOL)
            case "eq" | "ne":
                same = values.equal(args[0], args[1])
                return Val(same if name == "eq" else not_(same), BOOL)
            case "lt" | "le":
                return Val(values.less(args[0], args[1], name == "lt"), BOOL)
            case "gt" | "ge":
                return Val(values.less(args[1], args[0], name == "gt"), BOOL)
            case "among":
                return Val(or_(values.equal(args[0], x) for x in args[1:]), BOOL)
            case "contains":
                return Val(self.includes(args[0], args[1]), BOOL)
            case "reverse_slice":
                base = self.indexable(args[0])
                return Val(theory.on("reversed", base.term), base.ty)
            case "slice":
                return self.sliced(args)
            case "index":
                self.check_subscript(args[0], args[1], op.asserts, span)
                return self.subscript(args[0], args[1])
            case "format" | "str":
                spec = op.args[1] if name == "format" else ir.Const("")
                assert isinstance(spec, ir.Const) and isinstance(spec.value, str)
                return self.shown(args, op.asserts, span, text, spec.value)
            case "concat":
                result = theory.nil(theory.sort(STR))
                for i, part in enumerate(args):
                    result = part.term if i == 0 else theory.concat(result, part.term)
                return Val(result, STR)
            case "len":
                if isinstance(args[0].ty, TupleFix):
                    return Val(num(len(args[0].ty.items)), INT)
                if isinstance(args[0].ty, SetOf):
                    return Val(theory.on("card", args[0].term), INT)
                return Val(theory.length(self.indexable(args[0]).term), INT)
            case "bisect_left" | "bisect_right":
                base = self.indexable(args[0])
                place = self.context.place(base, args[1], op.name == "bisect_right")
                self.assume(num(0) <= place, place <= theory.length(base.term))
                return Val(place, INT)
            case "sum":
                total = theory.on("sum", values.coerce(self.indexable(args[0]), TupleOf(INT)).term)
                start = args[1] if len(args) > 1 else keywords.get("start")
                return Val(total if start is None else start.term + total, INT)
            case "list" | "tuple":
                return self.converted(name, args, ty)
            case "unpack":
                whole, count = self.converted("tuple", args[:1], ty), op.args[1]
                assert isinstance(count, ir.Const) and isinstance(count.value, int)
                self.succeeds(eq(theory.length(whole.term), num(count.value)), "ValueError", op.asserts, span, f"{count.value} parts for {text}")
                elem = element(whole.ty)
                assert elem is not None
                return values.tuple([Val(theory.at(whole.term, num(i)), elem) for i in range(count.value)])
            case "int":
                return self.to_integer(args[0], op.asserts, span, text)
            case "ord":
                self.prove("one character", eq(theory.length(args[0].term), num(1)), span, text)
                return Val(theory.at(args[0].term, num(0)), INT)
            case "chr":
                (a,) = integers()
                self.succeeds(and_((num(0) <= a, a < num(CODE_POINTS))), "ValueError", op.asserts, span, text)
                theory.sort(STR)
                return values.character(a)
            case "clone" | "list.copy" | "dict.copy" | "set.copy":
                return args[0]
            case "replace":
                return self.changed(args[0], keywords, span)
            case "list.count" | "tuple.count":
                base = self.indexable(args[0])
                return Val(theory.on("count", base.term, self.equal_to(base, args[1])), INT)
            case "list.index" | "tuple.index":
                base = self.indexable(args[0])
                x = self.equal_to(base, args[1])
                self.succeeds(theory.contains(base.term, x), "ValueError", op.asserts, span, text)
                return Val(theory.first(base.term, x), INT)
            case "or" | "dict" | "dict.get":
                return self.table(name, args, ty)
            case _ if name.startswith("str."):
                return self.text_method(name.removeprefix("str."), args, op.asserts, span, text)
            case _:
                raise Unsupported(f"`{name}`")

    def equal_to(self, sequence: Val, wanted: Val) -> Term:
        """What a method of a sequence looks for among the elements."""
        elem = element(sequence.ty)
        assert elem is not None
        self.values.require_plain(elem)
        return self.values.coerce(wanted, elem).term

    def as_set(self, value: Val, ty: SetOf) -> Term:
        """The elements of an iterable, as a set of this type."""
        if isinstance(value.ty, SetOf):
            return self.values.coerce(value, ty).term
        if value.ty == STR:
            sequence = self.whole(self.view_of(value))
        else:
            sequence = self.values.coerce(self.indexable(value), TupleOf(ty.elem))
        return self.theory.call(f"of.{self.theory.sort(ty)}", sequence.term)

    def set_operation(self, name: str, args: Sequence[Val], ty: Ty) -> Val:
        """An operation on sets without effects."""
        theory = self.theory
        if name in ("set", "frozenset"):
            wanted = next((m for m in members(ty) if isinstance(m, SetOf)), None)
            if wanted is None:
                raise Unsupported("a set of unknown type")
            return Val(self.as_set(args[0], wanted), wanted) if args else self.values.set((), wanted)
        first, own = args[0].term, args[0].ty
        assert isinstance(own, SetOf)
        other = self.as_set(args[1], own)
        op = _SET_OPERATIONS[name]
        if op in ("subset", "superset"):
            return Val(theory.on("subset", *((first, other) if op == "subset" else (other, first))), BOOL)
        if op == "disjoint":
            return Val(theory.on("equal", theory.on("both", first, other), self.values.set((), own).term), BOOL)
        return Val(theory.on(op, first, other), own)

    def table(self, name: str, args: Sequence[Val], ty: Ty) -> Val:
        """An operation on dictionaries without effects."""
        found = self.mapping(args[0]) if args else None
        if args and found is None:
            wanted = next((m for m in members(ty) if isinstance(m, DictOf)), None)
            return self.tabulate(self.view_of(args[0]), lambda pair: (TRUE, pair), wanted)
        if found is None or not isinstance(found.ty, (DictOf, MapView)):
            wanted = next((m for m in members(ty) if isinstance(m, DictOf)), None)
            if wanted is None:
                raise Unsupported("an empty `dict` of unknown type")
            return self.values.dictionary((), (), wanted)
        result = DictOf(found.ty.key, found.ty.value)
        if name == "dict":
            return Val(found.term, result)
        if name == "or":
            return Val(self.theory.on("merged", found.term, self.values.coerce(args[1], result).term), result)
        return self.looked_up(found, self.key(found, args[1]), args[2] if len(args) > 2 else self.values.constant(None))

    def looked_up(self, table: Val, key: Term, default: Val) -> Val:
        value = self.entry_of(table, key)
        want = joined(value.ty, default.ty)
        return Val(ite(self.theory.on("has", table.term, key), self.values.coerce(value, want).term,
                       self.values.coerce(default, want).term), want)

    def repeated(self, args: Sequence[Val]) -> Val:
        """`xs * n`. A result that is too long for the machine is an abort, like every other one."""
        sequence, times = (args[1], args[0]) if args[0].ty == INT else (args[0], args[1])
        base = self.indexable(sequence) if sequence.ty != STR else sequence
        return Val(self.theory.repeated(base.term, times.term), base.ty)

    def bounds(self, xs: Term, start: Val, end: Val) -> tuple[Term, Term]:
        """Where `xs[start:end]` begins and ends."""
        length = self.theory.length(xs)
        order = Order(self.now.facts)

        def clamp(bound: Val) -> Term:
            index = self.values.coerce(bound, INT).term
            low = index if order.nonnegative(index) else self.position(index, length)
            if low != index or not order.nonnegative(index):
                low = ite(compare("<", low, num(0)), num(0), low)
            return low if order.at_most(low, length) else ite(compare("<", length, low), length, low)

        high = length if end.ty == NONE else clamp(end)
        low = num(0) if start.ty == NONE else clamp(start)
        if low != num(0) and high != length and not order.at_most(low, high):
            low = ite(compare("<", high, low), high, low)
        return low, high

    def sliced(self, args: Sequence[Val]) -> Val:
        base, theory = self.indexable(args[0]), self.theory
        low, high = self.bounds(base.term, args[1], args[2])
        result = base.term if args[2].ty == NONE else theory.take(base.term, high)
        return Val(result if args[1].ty == NONE else theory.drop(result, low), base.ty)

    def shown(self, args: Sequence[Val], asserts: bool, span: Span, text: str, spec: str) -> Val:
        """`str(x)` and f-string fields."""
        theory, values = self.theory, self.values
        if not args:
            return values.constant("")
        value = args[0]
        if value.ty == BOOL:
            return Val(ite(value.term, theory.text("True"), theory.text("False")), STR)
        if value.ty not in (STR, INT):
            raise Unsupported(f"`str` of `{show(value.ty)}`")
        if spec and spec != "d":
            return Val(theory.opaque("format", (value.term, args[1].term), theory.sort(STR)), STR)
        return value if value.ty == STR else Val(theory.digits(value.term), STR)

    def to_integer(self, value: Val, asserts: bool, span: Span, text: str) -> Val:
        if value.ty == INT:
            return value
        if value.ty == BOOL:
            return Val(ite(value.term, num(1), num(0)), INT)
        if value.ty != STR:
            raise Unsupported(f"`int` of `{show(value.ty)}`")
        valid, result = self.theory.number(value.term)
        self.succeeds(valid, "ValueError", asserts, span, text)
        return Val(result, INT)

    def converted(self, name: str, args: Sequence[Val], ty: Ty) -> Val:
        wanted = next((m for m in members(ty) if isinstance(m, ListOf if name == "list" else TupleOf)), None)
        if not args:
            if wanted is None:
                raise Unsupported(f"an empty `{name}` of unknown type")
            return self.values.sequence((), wanted)
        if args[0].ty == STR:
            base = self.whole(self.view_of(args[0]))
        else:
            base = self.indexable(args[0])
        elem = element(base.ty)
        assert elem is not None
        return Val(base.term, ListOf(elem) if name == "list" else TupleOf(elem))

    def changed(self, value: Val, keywords: dict[str, Val], span: Span) -> Val:
        """`replace(record, field=...)`"""
        record = next((m for m in members(value.ty) if isinstance(m, Record)), None)
        if record is None or not isinstance(value.ty, Record):
            raise Unsupported("`replace` on a union of records")
        fields = self.context.module.records[record.name].fields
        return self.build(record.name, [keywords.get(f.name) or self.values.field(value, f.name) for f in fields], record, span)

    def text_method(self, name: str, args: Sequence[Val], asserts: bool, span: Span, text: str) -> Val:
        theory = self.theory
        terms = [self.converted("list", [a], UNKNOWN).term if i == 1 and name == "join" else a.term for i, a in enumerate(args)]
        if name in ("index", "rindex"):
            result = text_method(theory, "find" if name == "index" else "rfind", terms)
            self.succeeds(not_(eq(result, num(-1))), "ValueError", asserts, span, text)
            return Val(result, INT)
        if name in ("ljust", "rjust", "center", "zfill"):
            self.prove("width fits", and_((num(-INDEX_LIMIT) <= terms[1], terms[1] < num(INDEX_LIMIT))), span, text)
            if len(terms) == 3:
                self.prove("one character", eq(theory.length(terms[2]), num(1)), span, text)
        if name in ("split", "rsplit", "partition", "rpartition") and len(terms) > 1:
            self.succeeds(num(0) < theory.length(terms[1]), "ValueError", asserts, span, text)
        if name in ("split", "rsplit") and len(terms) == 3 or name == "replace" and len(terms) == 4:
            self.prove("count fits", and_((num(-INDEX_LIMIT) <= terms[-1], terms[-1] < num(INDEX_LIMIT))), span, text)
        return Val(text_method(theory, name, terms), STR_METHODS[name].result)

    # --- operations that change their first argument ---------------------------------------------------------------------------

    def procedure(self, op: ir.Op, target: Val, args: Sequence[Val], keywords: dict[str, Val], span: Span) -> tuple[Val, Val]:
        """The result, and the new value of the target."""
        theory, values = self.theory, self.values
        if isinstance(target.ty, DictOf):
            return self.changed_table(op, target, args, span)
        if isinstance(target.ty, SetOf):
            return self.changed_set(op, target, args, span)
        base = self.indexable(target)
        if not isinstance(base.ty, ListOf):
            raise Unsupported(f"changing `{show(target.ty)}`")
        xs, elem = base.term, base.ty.elem
        size = theory.length(xs)
        text = self.context.source(span)
        done = values.constant(None)
        self.assume(size < num(INDEX_LIMIT))
        match op.name:
            case "list.append":
                return done, Val(theory.append(xs, values.coerce(args[0], elem).term), base.ty)
            case "list.extend" | "iadd":
                return done, Val(theory.concat(xs, values.coerce(self.converted("list", args, base.ty), base.ty).term), base.ty)
            case "list.clear":
                return done, values.sequence((), base.ty)
            case "list.reverse":
                return done, Val(theory.on("reversed", xs), base.ty)
            case "list.pop" | "list.__delitem__":
                index = values.coerce(args[0], INT).term if args else num(-1)
                self.prove("index fits", and_((num(-INDEX_LIMIT) <= index, index < num(INDEX_LIMIT))), span, text)
                self.succeeds(self.in_range(base, index), "IndexError", op.asserts, span, text)
                where = self.position(index, size)
                rest = theory.without(xs, where) if args else theory.take(xs, where)
                return Val(theory.at(xs, where), elem) if op.name == "list.pop" else done, Val(rest, base.ty)
            case "list.%heappush":
                return done, self.context.arrows.pushed(base, args[0])
            case "list.%heappop":
                self.succeeds(num(0) < size, "IndexError", op.asserts, span, text)
                return Val(theory.at(xs, num(0)), elem), self.context.arrows.popped(base)
            case "list.%heapify":
                return done, self.context.arrows.heapified(base)
            case "list.remove":
                x = self.equal_to(base, args[0])
                self.succeeds(theory.contains(xs, x), "ValueError", op.asserts, span, text)
                return done, Val(theory.without(xs, theory.first(xs, x)), base.ty)
            case "list.%cut" | "list.%paste":
                *given, start, end = args
                low, high = self.bounds(xs, start, end)
                front = theory.nil(xs.sort) if start.ty == NONE else theory.take(xs, low)
                for ys in given:
                    front = theory.concat(front, values.coerce(self.converted("list", [ys], base.ty), base.ty).term)
                if end.ty == NONE:
                    return done, Val(front, base.ty)
                rest = theory.drop(xs, high)
                return done, Val(rest if start.ty == NONE and not given else theory.concat(front, rest), base.ty)
            case "list.%insort_left" | "list.%insort_right":
                where = self.context.place(base, args[0], op.name == "list.%insort_right")
                self.assume(num(0) <= where, where <= size)
                front = theory.append(theory.take(xs, where), values.coerce(args[0], elem).term)
                return done, Val(theory.concat(front, theory.drop(xs, where)), base.ty)
            case "list.insert":
                index = values.coerce(args[0], INT).term
                self.prove("index fits", and_((num(-INDEX_LIMIT) <= index, index < num(INDEX_LIMIT))), span, text)
                low = self.position(index, size)
                low = low if Order(self.now.facts).nonnegative(low) else ite(low < num(0), num(0), low)
                where = low if Order(self.now.facts).at_most(low, size) else ite(size < low, size, low)
                front = theory.append(theory.take(xs, where), values.coerce(args[1], elem).term)
                return done, Val(theory.concat(front, theory.drop(xs, where)), base.ty)
            case _:
                raise Unsupported(f"`{op.name}`")

    def changed_table(self, op: ir.Op, target: Val, args: Sequence[Val], span: Span) -> tuple[Val, Val]:
        """`procedure` for a dictionary."""
        assert isinstance(target.ty, DictOf)
        theory, table, done = self.theory, target.term, self.values.constant(None)
        match op.name:
            case "dict.clear":
                return done, self.values.dictionary((), (), target.ty)
            case "dict.update" | "ior":
                return done, Val(theory.on("merged", table, self.values.coerce(args[0], target.ty).term), target.ty)
            case "dict.setdefault":
                key = self.key(target, args[0])
                result = self.looked_up(target, key, self.values.coerce(args[1], target.ty.value))
                return result, Val(theory.on("set", table, key, result.term), target.ty)
            case "dict.__delitem__":
                self.check_subscript(target, args[0], op.asserts, span)
                return done, Val(theory.on("without", table, self.key(target, args[0])), target.ty)
            case "dict.pop":
                key = self.key(target, args[0])
                if len(args) == 1:
                    self.check_subscript(target, args[0], op.asserts, span)
                    result = self.entry_of(target, key)
                else:
                    result = self.looked_up(target, key, args[1])
                return result, Val(theory.on("without", table, key), target.ty)
            case _:
                raise Unsupported(f"`{op.name}`")

    def changed_set(self, op: ir.Op, target: Val, args: Sequence[Val], span: Span) -> tuple[Val, Val]:
        """`procedure` for a set."""
        assert isinstance(target.ty, SetOf)
        theory, s, ty, done = self.theory, target.term, target.ty, self.values.constant(None)
        match op.name:
            case "set.clear":
                return done, self.values.set((), ty)
            case "set.add" | "set.discard" | "set.remove":
                x = self.values.coerce(args[0], ty.elem).term
                if op.name == "set.remove":
                    self.succeeds(theory.on("in", s, x), "KeyError", op.asserts, span, self.context.source(span))
                return done, Val(theory.on("add" if op.name == "set.add" else "without", s, x), ty)
            case "set.update":
                return done, Val(theory.on("union", s, self.as_set(args[0], ty)), ty)
            case "ior" | "iand" | "isub" | "ixor":
                return done, Val(theory.on(_SET_OPERATIONS[op.name[1:]], s, self.as_set(args[0], ty)), ty)
            case _:
                raise Unsupported(f"`{op.name}`")

    # --- statements ---------------------------------------------------------------------------------------------------------------

    def block(self, body: ir.Block) -> None:
        for stmt in body:
            if self.state is None:
                return
            self.statement(stmt)

    def statement(self, stmt: ir.Statement) -> None:
        outer, self.where = self.where, stmt.span
        self._statement(stmt)
        self.where = outer

    def _statement(self, stmt: ir.Statement) -> None:
        match stmt:
            case ir.Let(None, ir.Call(function, args, asserts), span):
                self.call(function, args, asserts, span, unused=True)
            case ir.Let(target, value, span, ty):
                result = self.evaluate(value, ty, span)
                if target is None:
                    return
                if isinstance(result, Lazy) and not target.startswith("%"):
                    wanted = next((m.elem if isinstance(m, ListOf) else m for m in members(ty) if isinstance(m, (ListOf, DictOf))), None)
                    result = self.image(result, None if isinstance(wanted, Unknown) else wanted)
                elif isinstance(result, Val):
                    result = self.named(target, result)
                self.store(target, result)
            case ir.Unpack(targets, arg):
                self.bind_target(targets, self.value(arg))
            case ir.Probe(place, asserts, span):
                self.check_place(place, asserts, span)
            case ir.Reached(_, place):
                self.reached(place)
            case ir.Again(name, place):
                self.store(name, self.load(place))
            case ir.Store(place, arg, asserts, span):
                new = self.value(arg)
                self.check_place(place, asserts, span, stored=True)
                self.update(place, new)
            case ir.Swap(first, second):
                a, b = self.load(first), self.load(second)
                self.write(first, b)
                self.write(second, a)
                self.uphold(first)
                self.uphold(second)
            case ir.If(condition, then, orelse, span):
                test, before = self.truth(condition), self.now
                if self.context.known is not None and (text := self.context.source(span)).startswith(("if ", "elif ")):
                    text = text.removeprefix("el").removesuffix(" ...")
                    self.note(test, span, text, "if")
                    self.note(not_(test), span, text, "else")
                ends: list[State | None] = []
                for guard, branch in ((test, then), (not_(test), orelse)):
                    self.state = before.branch(guard)
                    self.block(branch)
                    ends.append(self.state)
                self.state = self.join(test, before, ends[0], ends[1])
            case ir.While():
                self.while_loop(stmt)
            case ir.For():
                self.for_loop(stmt)
            case ir.Match(subject, cases):
                self.match(self.value(subject), cases)
            case ir.Try():
                self.try_statement(stmt)
            case ir.Raise(exception, args):
                self.raise_statement(exception, args)
            case ir.Return(arg):
                self.leave("return", self.value(arg))
            case ir.Assert(condition, span):
                holds = self.truth(condition)
                self.prove("assertion", holds, span, self.context.source(span))
                if holds == FALSE:
                    self.state = None
            case ir.Unreachable(span):
                self.prove("unreachable", FALSE, span, self.context.source(span))
                self.state = None
            case ir.Break():
                self.leave("break")
            case ir.Continue():
                self.leave("continue")
            case ir.Ghost():
                if not self.pure:
                    self.block(self.context.lowerer.proof(stmt))

    def raise_statement(self, exception: str | None, args: Sequence[ir.Arg]) -> None:
        if self.pure:
            self.state = None
        elif exception is None:
            again = self.handling[-1]
            self.leave("raise", again.value, again.exception)
        else:
            fields = self.context.module.exceptions[exception].fields or ()
            parts = [self.values.coerce(self.value(a), f.ty) for f, a in zip(fields, args, strict=False)]
            self.refined_fields(exception, fields, parts, self.where)
            self.leave("raise", Val(self.exception(exception, [p.term for p in parts]), Exc(exception)), exception)

    # --- loops ----------------------------------------------------------------------------------------------------------------------

    def forget(self, names: set[str], done: Collection[Write], broken: Collection[str] = ()) -> None:
        """Replace the variables that a loop changes, or the parts that it changes, by unknown values of their declared types.

        `broken`: the invariants of the object of this method that it may not satisfy.
        """
        declared = self.context.local_types(self.function)
        live = [n for n in sorted(names) if n in self.now.env]
        state = self.now
        parts = {n: path for n in live if (path := common_place([w for w in done if w.name == n], names)) and self.is_there(n, path)}
        self.state = state.without(n for n in live if n not in parts)
        for name in live:
            if name in parts:
                part = self.unknown(name, self.load(ir.Place(name, parts[name])).ty)
                value = self.named(name, self.replaced(self.root(name), parts[name], part))
                self.state = self.now.bind(name, value)
            elif name in declared:
                value = self.fresh(name, declared[name])
                self.assume(self.context.refinements.of_type(value, broken=broken if self.owner is not None and name == self.owner.name else ()))
                self.assume(*(self.context.refinements.of_annotation(a, value) for a in self.refined.get(name, ())))
                self.state = self.now.bind(name, value)
            elif name.startswith("%") and isinstance(own := state.env[name], Val):           # a temporary with the elements of a loop
                value = self.unknown(name, own.ty)
                self.state = self.now.bind(name, value)

    def is_there(self, name: str, path: Sequence[ir.Projection]) -> bool:
        """Whether the facts say that a place exists. It is a part of a collection, and not only of an object."""
        value, found = self.root(name), False
        for step in path:
            if isinstance(step, ir.At) and step.index is not None:
                found = True
                if isinstance(value.ty, Union) or not {*conjuncts(self.has_element(value, self.value(step.index)))} <= {*self.now.facts}:
                    return False
            value = self.project(value, step)
        return found

    def kept(self, loop: ir.While | ir.For, changed: Iterable[str]) -> dict[str, tuple[Val, frozenset[str]]]:
        """The objects of which a loop changes only a part: what they are before it, and the fields that it leaves alone."""
        found: dict[str, tuple[Val, frozenset[str]]] = {}
        for name in sorted(changed):
            value = self.now.env.get(name)
            if isinstance(value, Val) and isinstance(value.ty, Record) and (names := self.context.kept((loop,), name, value.ty)):
                found[name] = value, names
        return found

    def filled(self, loop: ir.While | ir.For, changed: Iterable[str]) -> list[Callable[[], Term]]:
        """What still holds after some rounds for a collection of which a loop changes only elements, or that only functions of `heapq` change."""
        found: list[Callable[[], Term]] = []

        def note(old: Val, now: Callable[[], Val], own: Sequence[Write]) -> None:
            if isinstance(old.ty, (DictOf, ListOf)) and all(w.inside for w in own):
                found.append(lambda: self.still_there(old, now()))
            elif isinstance(old.ty, ListOf) and all(w.heap for w in own):
                found.append(lambda: implies(self.context.arrows.is_heap(old), self.context.arrows.is_heap(now())))

        done = [w for w in writes((loop,)) if w.name in changed]
        for name in sorted(changed):
            value = self.now.env.get(name)
            mine = [w for w in done if w.name == name]
            if not isinstance(value, Val):
                continue
            if isinstance(value.ty, (DictOf, ListOf)):
                note(value, partial(self.root, name), mine)
            elif isinstance(value.ty, Record) and all(w.field is not None for w in mine):
                for field in self.context.module.records[value.ty.name].fields:
                    own = [w for w in mine if w.field == field.name]
                    if own:
                        note(self.values.field(value, field.name), partial(self._field_of, name, field.name), own)
        return found

    def _field_of(self, name: str, field: str) -> Val:
        return self.values.field(self.root(name), field)

    def still_there(self, old: Val, new: Val) -> Term:
        """That a dictionary has all keys that it had, or a list its length."""
        if isinstance(old.ty, ListOf):
            return eq(self.theory.length(new.term), self.theory.length(old.term))
        assert isinstance(old.ty, DictOf)
        k = var("k", self.theory.sort(old.ty.key))
        before, now = (self.theory.on("has", d.term, k) for d in (old, new))
        return quantify("forall", [k], implies(before, now), [(before,), (now,)])

    def loop_formulas(self, ghost: ir.Ghost | None) -> tuple[list[ir.Formula], list[ir.Formula], ir.Block]:
        """The invariants, the measure, and the other statements of the block at the loop head."""
        if ghost is None:
            return [], [], ()
        names = dict(ghost.names)
        found = [(n, c) for n, c in clauses(ghost.statements) if n in ("invariant", "decreases")]
        calls = {id(c) for _, c in found}
        rest = tuple(s for s in ghost.statements if not (isinstance(s, ast.Expr) and id(s.value) in calls))
        lower = self.context.lowerer.formula
        return [lower(c.args[0], names) for n, c in found if n == "invariant"], \
            [lower(a, names) for n, c in found if n == "decreases" for a in c.args], \
            (replace(ghost, statements=rest),) if rest else ()

    def defined_loop(self, stmt: ir.For) -> None:
        """A loop in a definition."""
        before = self.now
        end = self.context.folds.end(summary(self, stmt, self.view(stmt.source)))
        if end.returned is not None:
            self.state = before.branch(eq(end.stop, RETURN))
            if self.state is not None:
                self.leave("return", end.returned)
            self.state = before.branch(not_(eq(end.stop, RETURN)))
        if self.state is not None:
            self.state = self.state.without(assigned((stmt,)) - end.variables.keys())
            for name, local in end.variables.items():
                self.state = self.now.bind(name, whole(self.values, local))

    def as_defined(self, state: State, end: End, stop: Term | None) -> State:
        """The state where a loop ends, or after some rounds, with what its definition says about the variables. `stop`: how it ends, if it is known."""
        how = or_(eq(end.stop, n) for n in (num(0), BREAK)) if stop is None else eq(end.stop, stop)
        values = [(state.env.get(name), local) for name, local in end.variables.items()]
        return state.knowing(how, *(eq(self.values.coerce(v, local.ty).term, whole(self.values, local).term) for v, local in values if isinstance(v, Val)))

    def loop(self, stmt: ir.While | ir.For, invariants: Sequence[ir.Formula], round_: Callable[[], State | None],
             at: Callable[[State, str], State], completed: Callable[[Sequence[State]], tuple[Term, Term]] | None = None,
             over: Callable[[Exit], State] = lambda e: e.state) -> None:
        """Prove the invariants on entry, execute one arbitrary round, and continue from its exits.

        `round_` runs the test and the body from the head and returns the state after the last round. `at` gives the
        environment of the invariants at a point: "entry", "head" or "end". `completed` gives what is known, from the
        states in which a round ends, about all rounds before this one, and about all rounds. `over` adds to the state in
        which the loop is left what its definition says; the exit after the last round has the kind "end".
        """
        if self.pure:
            raise Unsupported("a `while` loop in a definition")
        entry, span = self.now, self.where
        rounds, passed = repeating(stmt), handed_on(stmt)
        changed = assigned((rounds,))
        kept, filled = self.kept(rounds, changed), self.filled(rounds, changed)
        changes_owner = self.owner is not None and self.owner.name in changed
        broken = {name for loop, name in self.broken if loop == span}

        def intact() -> None:
            count = len(self.goals)
            self.intact_owner(span, broken)
            self.goals[count:] = [replace(g, every_round=g.text) for g in self.goals[count:]]

        if changes_owner:
            intact()
        for invariant in invariants:
            self.establish("invariant on entry", invariant, at(self.now, "entry").env)
        self.forget(changed, [*writes((rounds,))], broken)
        for view in stmt.views:
            self.state = self.now.bind(view.name, self.load(view.place))
        self.assume(*(self.same(old, self.root(n), names) for n, (old, names) in kept.items()))
        self.assume(*(claim() for claim in filled))
        self.interleave(entry.env, (n for n, h in self.context.histories(self.function).items() if h.owner in passed))
        self.state = at(self.now, "head")
        for invariant in invariants:
            fact = self.formula(invariant, self.now.env)
            self.note(fact, invariant.span, invariant.text, "invariant")
            self.assume(fact)
        with self.sink() as exits:
            after = round_()
            ends = [self.now] if self.reachable else []
        for exit_ in exits:
            if exit_.kind == "continue":
                ends.append(exit_.state)
        earlier, every = completed(ends) if completed is not None else (TRUE, TRUE)
        leaving = [over(Exit("end", after)).knowing(every)] if after is not None else []
        leaving += [over(e).knowing(earlier) for e in exits if e.kind == "break"]
        self.sinks[-1].extend(replace(e, state=over(e).knowing(earlier)) for e in exits if e.kind in ("return", "raise"))
        for end in ends:
            self.state = at(end.knowing(earlier) if isinstance(stmt, ir.For) and stmt.element is not None else end, "end")
            if changes_owner:
                intact()
            for name, (old, names) in kept.items():
                self.prove("unchanged", self.same(old, self.root(name), names), span, f"the loop does not change {_listed(name, names)}")
            for invariant in invariants:
                self.establish("invariant preserved", invariant, self.now.env)
        self.state = self.merge(leaving, entry)

    def while_loop(self, stmt: ir.While) -> None:
        invariants, measure, proof = self.loop_formulas(stmt.ghost)
        started: list[Term] = []
        first: list[Term] = []

        def sizes() -> list[Term]:
            """The measure here, if it says the same at every point of the loop where the variables are the same."""
            known = self.context.counter
            found = [self.context.weight(self.meaning(f, self.now.env)) for f in measure]
            return found if known == self.context.counter and all(n.startswith("%") for n in assigned(stmt.test)) else []

        def round_() -> State | None:
            self.block(stmt.test)
            if self.state is None:
                return None
            test, head = self.truth(stmt.condition), self.now
            self.state = head.branch(test)
            if self.state is not None:
                for formula in measure:
                    self.defined(formula, self.now.env)
                started.extend(self.context.weight(self.meaning(f, self.now.env)) for f in measure)
                self.block(proof)
                self.block(stmt.body)
            return head.branch(not_(test))

        def at(state: State, point: str) -> State:
            if point == "head" and first and (now := sizes()):         # every round makes it smaller, or there was none
                return state.knowing(or_((and_(eq(a, b) for a, b in zip(now, first, strict=True)), lexicographic(now, first))))
            if point == "end":
                if not measure:
                    self.missing("termination", stmt.span, "the loop needs `decreases(...)`")
                    return state
                with self.aside(state, pure=False):
                    for formula in measure:
                        self.defined(formula, self.now.env)
                    ended = [self.context.weight(self.meaning(f, self.now.env)) for f in measure]
                    self.prove("termination", lexicographic(ended, started), stmt.span, "the loop ends: `decreases(...)` gets smaller")
            return state

        first.extend(sizes())
        self.loop(stmt, invariants, round_, at)

    def for_loop(self, stmt: ir.For) -> None:
        if self.pure:
            self.defined_loop(stmt)
            return
        invariants, _, proof = self.loop_formulas(stmt.ghost)
        self.check_iterator(stmt.source, stmt.span)
        view = self.view(stmt.source)
        defined: Summary | None = None
        if self.context.compares_loops(self.function):
            with suppress(Unsupported):
                defined = summary(self, stmt, view)
        k = self.context.fresh("k", "Int")
        raw = view.whole()
        x = var("x", self.theory.elements[raw.sort])
        same = view.wrap(x)
        before = self.context.counter
        known: set[Term] = set()
        outer = self.now.env.get(stmt.done)
        collection = self.load(stmt.element.of) if stmt.element is not None else None
        whole: Ty | None = TupleOf(same.ty) if same.term == x else None         # the type of `done(...)`, if it can be expressed
        if isinstance(stmt.source, ir.Elements) and raw.sort == TEXT:
            whole = STR

        own: Elements | None = None
        head = self.now

        def sequence(state: State) -> Term:
            if stmt.element is None:
                return raw
            with self.aside(state, pure=True):
                return self.view(stmt.source).whole()                           # its elements can be others now

        def consumed(state: State, n: Term) -> State:
            """With the meaning of `done(...)` and of the counter after `n` rounds."""
            if stmt.counter is not None:
                item = view.item(n)
                state = state.bind(stmt.counter, item if item.ty == INT else self.values.component(item, 0))
            if whole is None:
                return state.without((stmt.done,))
            return state.bind(stmt.done, Val(self.theory.take(sequence(state), n), whole))

        def at(state: State, point: str) -> State:
            nonlocal own, head
            if point == "entry":
                return consumed(state, num(0))
            if point == "head":
                if stmt.element is not None and collection is not None:
                    own = self.elements(collection, self.load(stmt.element.of), k)
                    head = state = state.knowing(*own.untouched())
                if defined is not None:
                    state = self.as_defined(state, self.context.folds.end(defined, k), num(0))
                return consumed(state.knowing(num(0) <= k, k <= view.count), k)
            if own is not None:
                state = state.knowing(*own.ended(sequence(head), sequence(state)))
            return consumed(state, k + 1)

        def round_() -> State | None:
            start = self.now
            self.assume(k < view.count, self.theory.step(raw, k))
            item = view.item(k)
            self.assume(self.context.refinements.of_type(item))
            self.assume(*self.steps(item, raw))
            if (columns := self.theory.columns_of(raw)) is not None:
                self.assume(*(self.theory.step(c, k) for c in (*columns[1:], self.theory.paired(*columns[1:])) if c != raw))
            self.bind_target(stmt.target, item)
            if (own := stmt.element) is not None and collection is not None:
                table = self.mapping(collection)
                self.store(own.at, Val(k, INT) if table is None else self.view_of(self.values.columns(table)[0]).item(k))
                self.store(own.name, self.load(own.place))
            known.update(self.now.facts)
            self.block(proof)
            self.block(stmt.body)
            return consumed(start.knowing(eq(k, view.count)), view.count)

        def completed(ends: Sequence[State]) -> tuple[Term, Term]:
            if not ends:
                return eq(k, num(0)), eq(view.count, num(0))
            if own is None or stmt.element is None:
                learned = or_(and_(self.lasting(end.facts, known, before)) for end in ends)
                return self.for_rounds(k, k, learned), self.for_rounds(k, view.count, learned)
            found: list[Term] = []
            for end in ends:
                with self.aside(end, pure=True):
                    new = self.load(stmt.element.place).term
                found.append(and_(self.lasting(end.facts, known, before, (own, new))))
            learned = or_(found)
            said = own.rounds(learned)
            return self.for_rounds(k, k, said), and_((self.for_rounds(k, view.count, said), *own.by_key(learned)))

        def over(end: Exit) -> State:
            if defined is None or end.kind == "raise":
                return end.state
            final = self.context.folds.end(defined)
            if end.kind != "return":
                return self.as_defined(end.state, final, BREAK if end.kind == "break" else num(0))
            state = end.state.knowing(eq(final.stop, RETURN))
            if final.returned is None or end.value is None:
                return state
            return state.knowing(eq(self.values.coerce(end.value, final.returned.ty).term, final.returned.term))

        self.loop(stmt, invariants, round_, at, completed, over)
        if self.state is not None and defined is not None:
            self.state = self.as_defined(self.state, self.context.folds.end(defined), None)     # however it ended
        if self.state is not None:
            self.state = self.state.without((stmt.done,)) if outer is None else self.state.bind(stmt.done, outer)

    def elements(self, before: Val, now: Val, k: Term) -> Elements:
        table = self.mapping(before)
        if table is None:
            return Elements(self.theory, self.indexable(before).term, self.indexable(now).term, k, None)
        return Elements(self.theory, before.term, now.term, k, self.values.columns(table)[0].term)

    def lasting(self, facts: Sequence[Term], known: Collection[Term], before: int, own: tuple[Elements, Term] | None = None) -> Iterator[Term]:
        """The facts about values that are older than the constant with the number `before`, without what follows from others.

        `own`: the elements that the loop changes, and the one of this round at its end.
        """
        def is_old(term: Term) -> bool:
            return all((number_of(t) or 0) <= before for t in subterms([term]))

        meaning: dict[Term, Term] = {}
        others: list[Term] = []
        for fact in facts:
            if fact in known:
                continue
            if fact in self.context.definitions:
                meaning[fact.args[0]] = substitute(fact.args[1], meaning)
                continue
            if fact in self.context.implied:
                continue
            others.append(fact)
        told: Callable[[Term], Term] = partial(substitute, mapping=meaning)
        if own is not None:
            new, told = own[0].becomes(own[1], meaning, is_old)
            yield from new
        yield from (f for f in map(told, others) if f != TRUE and is_old(f))

    def for_rounds(self, k: Term, count: Term, learned: Term) -> Term:
        """What was learned in round `k` of a loop, for each of the first `count` rounds."""
        x = var(f"{k.op}@", "Int")
        found: list[Term] = []
        for fact in conjuncts(learned):
            bound: tuple[Term, ...] = (x,)
            body = substitute(fact, {k: x})
            while body.kind == "forall" and not {*bound} & {*body.bound}:
                bound, body = (*bound, *body.bound), body.args[0]
            if x in variables(body):
                each = self.quantify("forall", bound, implies(and_((num(0) <= x, x < count)), body))
                found += [each] if each.patterns else []
        return and_(found)

    def steps(self, item: Val, raw: Term) -> list[Term]:
        """If the loop counts, the step of every sequence at the counter."""
        index = item if item.ty == INT else None
        if isinstance(item.ty, TupleFix) and item.ty.items[0] == INT:
            index = self.values.component(item, 0)
        if index is None or not (raw.op == "range" or raw.op.startswith("zip<") and raw.args[0].op == "range"):
            return []
        found: list[Term] = []
        paired = raw.args if raw.op.startswith("zip<") else ()
        for value in dict.fromkeys((*paired, *(v.term for v in self.now.env.values() if isinstance(v, Val)))):
            if value.op != "range" and value.sort in self.theory.elements and value != raw:
                found.append(implies(and_((num(0) <= index.term, index.term < self.theory.length(value))),
                                     self.theory.step(value, index.term)))
        return found

    # --- match and try -----------------------------------------------------------------------------------------------------------------

    def match(self, subject: Val, cases: Sequence[ir.Case]) -> None:
        if not cases:
            self.state = None
            return
        first, *rest = cases
        before = self.now
        bound: dict[str, Val] = {}
        matched = self.matches(first.pattern, subject, bound)
        self.state = before.branch(matched)
        if self.state is None:
            self.state = before
            self.match(subject, rest)
            return
        for name, value in bound.items():
            self.store(name, value)
        chosen = matched
        if first.guard is not None:
            self.block(first.test)
            if not self.reachable:                                              # the guard always raises
                self.state = before.branch(not_(matched))
                if self.state is not None:
                    self.match(subject, rest)
                return
            guard = self.truth(first.guard)
            chosen = and_((matched, guard))
            learned = self.now.facts[len(before.facts):]
            before = before.knowing(*(f if f in self.context.definitions else implies(matched, f) for f in learned))
            self.state = replace(before.knowing(*learned), env=self.now.env).branch(chosen)
        self.block(first.body)
        end = self.state
        self.state = before.branch(not_(chosen))
        if self.state is not None:
            self.match(subject, rest)
        self.state = self.join(chosen, before, end, self.state)

    def matches(self, pattern: ir.Pattern, value: Val, bound: dict[str, Val]) -> Term:
        match pattern:
            case ir.AnyPattern():
                return TRUE
            case ir.LiteralPattern(literal):
                wanted = self.values.constant(literal)
                return or_(and_((test, self.values.equal(part, wanted))) for test, part in self.values.cases(value)
                           if part.ty == wanted.ty)
            case ir.TuplePattern(parts):
                return or_(and_((test, *(self.matches(p, self.values.component(part, i), bound) for i, p in enumerate(parts))))
                           for test, part in self.values.cases(value)
                           if isinstance(part.ty, TupleFix) and len(part.ty.items) == len(parts))
            case ir.ClassPattern(name, fields, whole):
                return or_(and_((test, self.matches(whole, part, bound),
                                 *(self.matches(p, self.values.field(part, f), bound) for f, p in fields)))
                           for test, part in self.values.cases(value) if runtime_class(part.ty) == name)
            case ir.BindPattern(target, inner):
                test = self.matches(inner, value, bound)
                bound[target.name] = self.narrowed(value, inner)
                return test
            case ir.OrPattern(options):
                return or_(self.matches(p, value, bound) for p in options)

    def narrowed(self, value: Val, pattern: ir.Pattern) -> Val:
        """The value under the type that a pattern leaves possible."""
        if isinstance(pattern, ir.ClassPattern) and isinstance(value.ty, Union):
            member = next((m for m in value.ty.members if runtime_class(m) == pattern.name), None)
            return value if member is None else self.values.coerce(value, member)
        return value

    def try_statement(self, stmt: ir.Try) -> None:
        if self.pure:
            raise Unsupported("`try` in a definition")
        before = self.now
        with self.sink() as outer:
            ends: list[State] = []
            with self.sink() as inner:
                self.catching.append(frozenset(c for h in stmt.handlers for c in h.classes))
                self.block(stmt.body)
                self.catching.pop()
            self.block(stmt.orelse)
            if self.reachable:
                ends.append(self.now)
            for exit_ in inner:
                handler = next((h for h in stmt.handlers if exit_.exception in h.classes), None)
                if exit_.kind != "raise" or handler is None:
                    outer.append(exit_)
                    continue
                self.state = exit_.state
                if handler.name is not None and exit_.value is not None:
                    self.store(handler.name, exit_.value)
                self.handling.append(exit_)
                self.block(handler.body)
                self.handling.pop()
                if self.reachable:
                    ends.append(self.now)
        for exit_ in outer:
            self.state = exit_.state
            self.block(stmt.final)
            if self.reachable:
                self.sinks[-1].append(replace(exit_, state=self.now))
        self.state = self.merge(ends, before)
        if self.state is not None:
            self.block(stmt.final)

    # --- pure functions ------------------------------------------------------------------------------------------------------------------

    def result_term(self, body: ir.Block, ty: Ty) -> Term:
        """The value that a block returns, as one term. Where it raises, the term means nothing in particular."""
        with self.sink() as exits:
            self.block(body)
        returned = [(path_condition(e.state), e.value) for e in exits if e.kind == "return" and e.value is not None]
        if self.state is not None and ty == NONE:
            returned.append((path_condition(self.state), self.values.constant(None)))
        if not returned:
            raise Unsupported("a function that never returns")
        return self.values.choose(returned, ty).term
