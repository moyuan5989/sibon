"""What the functions of a module mean to each other: contracts, definitions and constants."""
from __future__ import annotations

import ast
from collections.abc import Callable, Mapping, Sequence
from typing import Literal

from sibon.tool.bir import ir
from sibon.tool.bir.lower import Lowerer, conjunction
from sibon.tool.source import SourceFile, Span
from sibon.tool.surface.agree import has_contract
from sibon.tool.surface.blocks import body_after_docstring, contract_block
from sibon.tool.types.check import TypedModule, components
from sibon.tool.types.helpers import helpers
from sibon.tool.types.symbols import Function, has_loop
from sibon.tool.types.ty import INT as INTEGER
from sibon.tool.types.ty import ListOf, Record, Ty, begins, element
from sibon.tool.vc.choices import Choices, Image, Search
from sibon.tool.vc.contracts import RESULT, Contract, Raises, Refinements, contract_of
from sibon.tool.vc.execute import Executor
from sibon.tool.vc.folds import Folds
from sibon.tool.vc.history import History, histories
from sibon.tool.vc.lookups import changes
from sibon.tool.vc.orders import Functions
from sibon.tool.vc.sizes import size, varies
from sibon.tool.vc.state import Known, State, writes
from sibon.tool.vc.terms import (
    BOOL, INT, TRUE, Term, Unsupported, and_, app, captures, eq, implies, ite, mul, not_, num, or_, quantify, rewrite, substitute, subterms,
    value_of, var, variables,
)
from sibon.tool.vc.theory import TEXT, UNFOLDINGS, Axiom, Theory, fits, lexicographic
from sibon.tool.vc.values import Val, Values

MODULE = "<module>"
PATTERNS = 4                                    # for the induction hypothesis of a lemma
ARITHMETIC = frozenset({"+", "-", "*"})
SHORT = 12                                      # the subterms of a function that is the same as what it looks up


def _cycles(calls: Mapping[str, set[str]]) -> dict[str, set[str]]:
    """For each function that can lead back to itself, the functions on the way."""
    groups: dict[int, set[str]] = {}
    for name, number in components(calls).items():
        groups.setdefault(number, set()).add(name)
    return {n: group for group in groups.values() for n in group if len(group) > 1 or n in calls.get(n, ())}


def _refuses(stmt: ast.stmt) -> bool:
    """Whether a statement is `if p: raise E(...)`."""
    return isinstance(stmt, ast.If) and not stmt.orelse and [*map(type, stmt.body)] == [ast.Raise]


type Broken = frozenset[tuple[Span, str]]                 # a loop and the name of an invariant of its object


class Context:
    def __init__(self, src: SourceFile, typed: TypedModule, deep: bool = False, parts: Mapping[str, frozenset[str]] | None = None,
                 broken: Mapping[str, Broken] | None = None) -> None:
        self.src = src
        self.parts = parts or {}                          # the helpers that are a part of each function, see `types/helpers.py`
        self.broken = {**(broken or {})}                  # the class invariants that the loops of each function break for a while
        self.deep = deep                                  # callers look at bodies even if there is a contract or a loop
        self.typed = typed
        self.module = typed.module
        self.nowhere = Span(src.path, 1, 1, 1, 1)         # of an operation that no obligation belongs to
        self.theory = Theory(typed.module)
        self.values = Values(self.theory)
        self.arrows = Functions(self.values)
        self.lowerer = Lowerer(src, typed, helpers(typed))
        self.functions = typed.module.everything
        self.refinements = Refinements(typed.module, self.values, lambda name: self.constant(name).term, self.invariant, self.invariant_parts)
        self._invariants: dict[str, tuple[Term, Term] | None] = {}
        self._cycles = _cycles(typed.calls)
        self.definitions: set[Term] = set()             # equations that define a new constant
        self.implied: set[Term] = set()                 # goals that follow from the facts before them, not claims of the program
        self.known: dict[Term, Known] | None = None     # where the facts about the current function come from, if somebody asks
        self.counter = 0
        self._contracts: dict[str, Contract] = {}
        self._constants: dict[str, Val] = {}
        self._changes: dict[str, tuple[frozenset[str], ...]] = {}
        self._histories: dict[str, Mapping[str, History]] = {}
        self.images: dict[str, Image] = {}
        self._ordered: set[tuple[str, str]] = set()
        self._images: dict[tuple[str, Term, tuple[Term, ...]], str] = {}
        self._axioms: dict[str, tuple[Axiom, ...]] = {}
        self._shorts: dict[str, tuple[tuple[Term, ...], Term] | None] = {}
        self.choices = Choices(self.arrows, self.images, self.image)
        self.folds = Folds(self.theory, self.image)

    def restart(self) -> None:
        """Number the constants of the next function from 1, so that its queries do not depend on the ones before it.

        They can get the names of earlier constants, so what is known about those must go.
        """
        self.counter = 0
        self.definitions.clear()
        self.implied.clear()
        if self.known is not None:
            self.known.clear()

    def fresh(self, name: str, sort: str) -> Term:
        self.counter += 1
        return app(f"{name}!{self.counter}", (), sort)

    def source(self, span: Span) -> str:
        """The first line of the source text of a span."""
        lines = self.src.lines_of(span.file)[span.line - 1:span.end_line]
        if len(lines) == 1:
            return lines[0][span.col - 1:span.end_col - 1]
        return lines[0][span.col - 1:].strip() + " ..."

    @staticmethod
    def shown(annotation: ast.expr) -> str:
        return ast.unparse(annotation)

    def local_types(self, function: str) -> Mapping[str, Ty]:
        params = {p.name: p.ty for p in self.functions[function].params}
        return params | dict(self.typed.local_types.get(function, {}))

    def refined_locals(self, function: str) -> Mapping[str, list[ast.expr]]:
        """The local variables whose annotations say more than a type."""
        found: dict[str, list[ast.expr]] = {}
        for node in ast.walk(self.functions[function].node) if function in self.functions else ():
            if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and self.refinements.is_refined(node.annotation):
                found.setdefault(node.target.id, []).append(node.annotation)
        return found

    # --- contracts --------------------------------------------------------------------------------------

    def histories(self, name: str) -> Mapping[str, History]:
        """The histories that the specifications of a function mention."""
        if name not in self._histories:
            self._histories[name] = histories(self.functions[name], self.module) if name in self.functions else {}
        return self._histories[name]

    def contract(self, name: str) -> Contract:
        if name not in self._contracts:
            self._contracts[name] = contract_of(self.functions[name], self.lowerer)
        return self._contracts[name]

    # --- what stays the same -----------------------------------------------------------------------------

    def fields(self, ty: Ty) -> frozenset[str]:
        return frozenset(f.name for f in self.module.records[ty.name].fields) if isinstance(ty, Record) else frozenset()

    def kept(self, block: ir.Block, name: str, ty: Ty) -> frozenset[str]:
        """The fields of an object that a block leaves alone."""
        return self._kept(block, name, ty, self.changes)

    def _kept(self, block: ir.Block, name: str, ty: Ty, changes: Callable[[str], Sequence[frozenset[str]]]) -> frozenset[str]:
        left = self.fields(ty)
        for write in writes(block):
            if write.name != name or not left:
                continue
            if write.field is not None:
                left -= {write.field}
            elif write.call is None or not isinstance(self.functions[write.call[0]].params[write.call[1]].ty, Record):
                return frozenset()                              # a parameter of a union type can stand for the object too
            else:
                left -= changes(write.call[0])[write.call[1]]
        return left

    def changes(self, function: str) -> tuple[frozenset[str], ...]:
        """The fields of each parameter that a function can change: those that it or a function that it calls assigns or passes on."""
        if function not in self._changes:
            bodies: dict[str, ir.Block | None] = {}
            waiting = [function]
            while waiting:
                name = waiting.pop()
                if name not in bodies and name not in self._changes:
                    fn = self.functions[name]
                    bodies[name] = None if fn.trusted or fn.declared or not fn.supported else self.lowerer.function(fn).body
                    waiting += [w.call[0] for w in writes(bodies[name] or ()) if w.call is not None]
            found = {n: tuple(frozenset[str]() if b is not None else self.fields(p.ty) for p in self.functions[n].params) for n, b in bodies.items()}
            before = None
            while found != before:
                before = {**found}
                known = {**self._changes, **found}
                for name, body in bodies.items():
                    if body is not None:
                        found[name] = tuple(self.fields(p.ty) - self._kept(body, p.name, p.ty, known.__getitem__) for p in self.functions[name].params)
            self._changes |= found
        return self._changes[function]

    def unchanged(self, function: str) -> dict[str, tuple[str, ...]]:
        """The fields that a function cannot change, for each parameter that it can change."""
        changes = zip(self.functions[function].params, self.changes(function), strict=True)
        return {p.name: tuple(sorted(self.fields(p.ty) - changed)) for p, changed in changes if p.mode == "mut"}

    # --- parameters and results --------------------------------------------------------------------------

    def parameter_condition(self, fn: Function, name: str, value: Val) -> Term:
        """What the annotation of a parameter says about its value."""
        args = fn.node.args
        annotation = next(a.annotation for a in (*args.posonlyargs, *args.args, *args.kwonlyargs) if a.arg == name)
        return self.refinements.of_annotation(annotation, value) if not fn.invariant else self.refinements.of_type(value, before=fn)

    def parameter_statement(self, fn: Function, name: str, value: Val) -> Term:
        """The part of `parameter_condition` that does not hold for every value of the type."""
        args = fn.node.args
        annotation = next(a.annotation for a in (*args.posonlyargs, *args.args, *args.kwonlyargs) if a.arg == name)
        return self.refinements.stated(annotation, value)

    def result_condition(self, fn: Function, value: Val) -> Term:
        return self.refinements.of_annotation(fn.node.returns, value)

    def invariant(self, fn: Function, value: Val) -> Term:
        """What a class invariant says about an object: its body, or an application of it if the body has loops."""
        if fn.name not in self._invariants:
            this = Val(var(f"p.{fn.params[0].name}", value.term.sort), value.ty)
            executor = Executor(self, fn.name, pure=True)
            executor.state = State({fn.params[0].name: this})
            try:
                self._invariants[fn.name] = this.term, executor.result_term(self.lowerer.function(fn).body, fn.result)
            except Unsupported:
                self._invariants[fn.name] = None
        known = self._invariants[fn.name]
        return self.apply(fn.name, [value.term]) if known is None else substitute(known[1], {known[0]: value.term})

    def invariant_parts(self, fn: Function, value: Val) -> list[tuple[str, Term]]:
        """The same as `invariant`, for each part of a conjunction with its source text."""
        [last, *more] = reversed(body_after_docstring(fn.node.body))
        if self.known is None or more or not isinstance(last, ast.Return) or last.value is None:
            return []
        this = {fn.params[0].name: value}
        executor = Executor(self, fn.name, pure=True)
        executor.state = State(this)
        try:
            formulas = [self.lowerer.formula(part, {n: n for n in this}) for part in conjunction(last.value)]
            return [(f.text, executor.formula(f, this)) for f in formulas]
        except Unsupported:
            return []

    def raised_as(self, clause: Raises) -> tuple[str, ...]:
        return (clause.exception,) if clause.exact else self.module.raised_as(clause.exception)

    def raise_condition(self, executor: Executor, name: str, clause: Raises, given: Mapping[str, Val]) -> Term:
        if clause.condition is not None:
            return executor.formula(clause.condition, given, given)
        if self.functions[name].effect:
            return self.fresh(f"raises.{clause.exception}", BOOL)
        return self.theory.opaque(f"raises.{name}.{clause.exception}", [v.term for v in given.values()], BOOL)

    def recursive(self, caller: str, callee: str) -> bool:
        """Whether a call of `callee` in `caller` can lead back to `caller`."""
        return callee in self._cycles.get(caller, ())

    def measure(self, executor: Executor, name: str, given: Mapping[str, Val]) -> tuple[Term, ...] | None:
        """What gets smaller with every recursive call. By default: the sizes of the arguments, and then the integers.

        The proof of a generic function stands for all its instances. So the parts of the measure depend on the declared
        types only, also in a call of an instance, where a value of type `T` can have a size or be an integer. Sizes are the
        ones in the instance: they are never smaller than those in the proof, in which a value of type `T` has the size 0.
        """
        stated = self.contract(name).decreases
        if stated:
            return tuple(self.weight(executor.meaning(f, given, given)) for f in stated)
        fn = self.functions[name]
        declared = {p.name: p.ty for p in self.functions[fn.origin or name].params}
        sized = [n for n in given if varies(self.theory, self.theory.sort(declared[n]))]
        return tuple(self.weight(given[n]) for n in (*sized, *(n for n in given if declared[n] == INTEGER))) or None

    def weight(self, value: Val) -> Term:
        return value.term if value.ty == INTEGER else size(self.theory, value.term)

    # --- constants ----------------------------------------------------------------------------------------

    def constant(self, name: str) -> Val:
        """A module constant. A literal stands for itself, anything else gets a name and an equation."""
        if name not in self._constants:
            ty = self.module.constants[name]
            executor = Executor(self, MODULE, pure=True)
            value = self.values.coerce(executor.meaning(self.lowerer.formula(self.constant_source(name), {}), {}), ty)
            if value_of(value.term) is None and value.term.args:
                symbol = f"const.{name}"
                self.theory.declare(symbol, (), value.term.sort)
                named = self.theory.call(symbol)
                self.theory.axioms.append(Axiom(symbol, eq(named, value.term), (frozenset({symbol}),)))
                value = Val(named, ty)
            self._constants[name] = value
        return self._constants[name]

    def constant_source(self, name: str) -> ast.expr:
        for node in self.module.constant_nodes:
            target = node.targets[0] if isinstance(node, ast.Assign) else node.target
            if isinstance(target, ast.Name) and target.id == name and node.value is not None:
                return node.value
        raise KeyError(name)

    # --- functions as symbols --------------------------------------------------------------------------------

    def apply(self, name: str, args: Sequence[Term], depth: int = UNFOLDINGS) -> Term:
        """The result of a function without effects. `depth`: how many times its definition can be unfolded from here."""
        short = self._short(name) if depth == UNFOLDINGS else None
        if short is not None:
            return substitute(short[1], dict(zip(short[0], args, strict=True)))
        symbol = f"fn.{name}" if depth == UNFOLDINGS else f"fn.{name}.{depth}"
        if symbol not in self.theory.functions:
            fn = self.functions[name]
            self.theory.declare(symbol, [self.theory.sort(p.ty) for p in fn.params], self.theory.sort(fn.result))
        return self.theory.call(symbol, *args)

    def _short(self, name: str) -> tuple[tuple[Term, ...], Term] | None:
        """The parameters and the result of a function that only looks something up, as in `return self.scores[player]`.

        It can refuse some arguments before. What it returns for those is never used, so this holds for all. Such a call is what it looks up, so a comprehension that has it is the same as one with the subscript.
        """
        if name not in self._shorts:
            self._shorts[name] = None                           # also while its own body is read
            fn, counter = self.functions[name], self.counter
            *checks, last = body_after_docstring(fn.node.body)[contract_block(fn.node) is not None:] or [ast.Pass()]
            plain = isinstance(last, ast.Return) and all(map(_refuses, checks)) and not (
                has_contract(fn.node) or self.contract(name).ensures or fn.procedure or fn.lemma or fn.trusted or fn.invariant or not fn.supported or fn.declared or self.recursive(name, name))
            if plain:
                bound = {p.name: Val(var(f"p.{p.name}", self.theory.sort(p.ty)), p.ty) for p in fn.params}
                made = self._definition(fn, bound, TRUE, UNFOLDINGS)
                if made is not None and self.counter == counter and self._is_short(fn, made):
                    self._shorts[name] = tuple(v.term for v in bound.values()), made
            self.counter = counter
        return self._shorts[name]

    def _is_short(self, fn: Function, body: Term) -> bool:
        fields = {name for cases in self.theory.datatypes.values() for case in cases for name, _ in case.fields}
        parts = [*subterms([body])]
        looks = all(not t.args or t.op in fields or t.op in ARITHMETIC or t.op.startswith(("get.", "at.")) for t in parts)
        return looks and len(parts) <= SHORT and self.result_condition(fn, Val(var("result", body.sort), fn.result)) == TRUE

    def reached(self, function: str) -> set[str]:
        """The functions that `function` can call, itself included if it is recursive. Constants can call some too.

        They come with the class invariants, unless an invariant needs `function` itself.
        """
        found = self._called((function, MODULE, ""))
        for info in self.module.records.values():
            for name in (m.name for m in info.invariants):
                needed = self._called((name,))
                if function != name and function not in needed:
                    found |= {name, *needed}
        return found & self.functions.keys()

    def compares_loops(self, function: str) -> bool:
        """Whether something that `function` can call is defined by a loop, so that it helps to know what its own loops compute."""
        called = (self.functions[n] for n in self.reached(function))
        return any(has_loop(f) and not f.procedure and not f.lemma and f.supported for f in called)

    def _called(self, callers: Sequence[str]) -> set[str]:
        found: set[str] = set()
        waiting = [n for caller in callers for n in self.typed.calls.get(caller, ())]
        while waiting:
            name = waiting.pop()
            if name not in found:
                found.add(name)
                waiting.extend(self.typed.calls.get(name, ()))
        return found

    def axioms_for(self, function: str, measure: tuple[Term, ...] | None, given: Mapping[str, Val] | None = None) -> list[Axiom]:
        """Contracts and definitions of everything that `function` can reach.

        A function that can call `function` back is known only where its measure is smaller than `measure`:
        there, induction gives its contract, and its definition terminates. A lemma has arguments (`given`) and also holds there.
        """
        found: list[Axiom] = []
        for name in sorted(self.reached(function)):
            if self.recursive(function, name):
                found += self._describe(name, measure) if measure is not None else ()
            else:
                if name not in self._axioms:
                    self._axioms[name] = tuple(self._describe(name, None))
                found += self._axioms[name]
        if given is not None and measure is not None and not self.recursive(function, function):
            found += self._hypothesis(self.functions[function], measure, given)
        return found

    def _hypothesis(self, fn: Function, below: tuple[Term, ...], given: Mapping[str, Val]) -> list[Axiom]:
        """A lemma holds for all arguments with a smaller measure. This spares its author the calls of the lemma itself.

        The solver uses it for the arguments that occur in the proof, and for `n - 1` and the parts of a tree in any case.
        """
        bound = {p.name: Val(var(f"p.{p.name}", self.theory.sort(p.ty)), p.ty) for p in fn.params}
        executor = Executor(self, fn.name, pure=True)
        executor.entry = bound
        try:
            guard = self._normal(executor, fn, bound)
            measure = self.measure(executor, fn.name, bound)
            assert measure is not None
            executor.state = State(bound)
            promised = and_(executor.formula(c, bound, bound) for c in self.contract(fn.name).ensures)
        except Unsupported:
            return []
        params = [v.term for v in bound.values()]
        known = implies(and_((guard, lexicographic(measure, below))), promised)
        if known == TRUE:
            return []
        found: list[Axiom] = []
        for name, value in given.items():
            for test, part in self._parts(value):
                others = {bound[n].term: v.term for n, v in given.items()} | {bound[name].term: part}
                found.append(Axiom(f"induction {fn.name}", implies(test, substitute(known, others)), (frozenset(),)))
        free = frozenset(variables(known))                              # not the variables of quantifiers inside
        patterns = [p for body in (promised, known) for p in executor.triggers(params, body)
                    if free.issuperset(v for t in p for v in variables(t))][:PATTERNS]
        patterns += [p for p in [tuple(rewrite(t, self._unfolded) for t in p) for p in patterns] if p not in patterns]
        if patterns:
            formula = quantify("forall", params, known, patterns)
            found.append(Axiom(f"induction {fn.name}", formula, tuple(frozenset(t.op for t in p) for p in patterns), extra=True))
        return found

    def _parts(self, value: Val) -> list[tuple[Term, Term]]:
        """What an induction usually goes back to, each with the condition for it."""
        if value.ty == INTEGER:
            return [(TRUE, value.term - 1)]
        found: list[tuple[Term, Term]] = []
        for test, case in self.values.cases(value):
            if isinstance(case.ty, Record):
                fields = [f.name for f in self.module.records[case.ty.name].fields if f.ty == value.ty]
                found += [(test, self.values.field(case, f).term) for f in fields]
        return found

    def _unfolded(self, term: Term) -> Term | None:
        """An application of a recursive function, as it occurs in a definition that has been unfolded once."""
        name = term.op.removeprefix("fn.")
        if name != term.op and name in self.functions and self.recursive(name, name):
            return self.apply(name, term.args, UNFOLDINGS - 1)
        return None

    def _describe(self, name: str, below: tuple[Term, ...] | None) -> list[Axiom]:
        fn = self.functions[name]
        if fn.procedure or fn.lemma or not fn.supported:
            return []
        try:
            bound = {p.name: Val(var(f"p.{p.name}", self.theory.sort(p.ty)), p.ty) for p in fn.params}
            args = [v.term for v in bound.values()]
            if self._short(name) is not None:
                return []                                               # there are no calls of it
            applied = Val(self.apply(name, args), fn.result)
            executor = Executor(self, name, pure=True)
            executor.entry = bound
            guard = self._normal(executor, fn, bound)
            if below is not None:
                measure = self.measure(executor, name, bound)
                if measure is None:
                    return []
                guard = and_((guard, lexicographic(measure, below)))
            executor.state = State(bound).knowing(guard)
            env = {**bound, RESULT: applied}
            promised = and_((self.result_condition(fn, applied),
                             *(executor.formula(c, env, bound) for c in self.contract(name).ensures)))
        except Unsupported:
            return []                                                   # a caller finds out by itself
        variables_ = [v for v in args if v.kind == "var"]
        found: list[Axiom] = []

        def add(label: str, body: Term, unfolds: bool = False) -> None:
            if body != TRUE:
                formula = quantify("forall", variables_, body, [(applied.term,)])
                found.append(Axiom(f"{label} {name}", formula, (frozenset({applied.term.op}),), unfolds))

        add("contract", implies(guard, promised))
        recursive = self.recursive(name, name)
        # Without recursion the equation only gives the body a name. So it holds for every object, and nobody has to prove invariants to use it.
        returns = guard if recursive else self._normal(executor, fn, bound, valid=False)
        for depth in range(UNFOLDINGS, 0, -1) if recursive else (UNFOLDINGS,):
            applied = Val(self.apply(name, args, depth), fn.result)
            body = self._definition(fn, bound, guard, depth)
            if body is None:
                break
            cases = self.theory.datatypes.get(body.sort, ())
            if not recursive and len(cases) == 1 and body.op == cases[0].name:
                # A caller that needs one item of a tuple or one field of an object does not have to look at the others.
                for (field, sort), part in zip(cases[0].fields, body.args, strict=True):
                    item = app(field, (applied.term,), sort)
                    formula = quantify("forall", variables_, implies(returns, eq(item, part)), [(item,)])
                    found.append(Axiom(f"definition {name}", formula, (frozenset({field, applied.term.op}),)))
                break
            add("definition", implies(returns, eq(applied.term, body)), recursive)
            if not recursive:
                add("parts", and_(self.theory.mention(t) for t in self.theory.below_quantifiers(body, given=variables_)))
            if recursive:
                add("folding", eq(applied.term, self.apply(name, args, depth - 1)), recursive)
        return found

    def _normal(self, executor: Executor, fn: Function, given: Mapping[str, Val], *, valid: bool = True) -> Term:
        """The arguments are allowed, and the function returns. `valid`: the arguments also satisfy what their types say about values."""
        executor.state = State(given)
        contract = self.contract(fn.name)
        for param in fn.params if valid else ():
            executor.assume(self.parameter_condition(fn, param.name, given[param.name]))
        for clause in contract.requires:
            executor.assume(executor.formula(clause, given, given))
        for declared in contract.raises:
            executor.assume(not_(self.raise_condition(executor, fn.name, declared, given)))
        return and_(executor.now.facts)

    def _definition(self, fn: Function, given: Mapping[str, Val], guard: Term, depth: int) -> Term | None:
        """The body as a term, if it has no loops. Calls that lead back to the function can be unfolded once less."""
        if fn.trusted:
            return None
        group = frozenset(n for n in self.functions if self.recursive(fn.name, n))
        executor = Executor(self, fn.name, pure=True, unfolding=dict.fromkeys(group, depth - 1))
        executor.state = State(given).knowing(guard)
        try:
            return executor.result_term(self.lowerer.function(fn).body, fn.result)
        except Unsupported:
            return None

    # --- comprehensions as functions ------------------------------------------------------------------------------

    def image(self, source: Term, x: Term, condition: Term, parts: Sequence[Term], sort: str) -> Term:
        """What a comprehension builds, as a function of the source and of the values that it captures.

        `parts`: the element, or the key and the value.
        """
        theory = self.theory
        captured = {t: var(f"c.{i}", t.sort) for i, t in enumerate(captures((condition, *parts), (x,)))}
        element = var("x", x.sort)
        condition, *parts = (substitute(t, captured | {x: element}) for t in (condition, *parts))
        key = (source.sort, condition, tuple(parts))
        name = self._images.get(key)
        if name is None:
            name = self._images[key] = f"image.{len(self._images)}"
            self.images[name] = Image(element, condition, tuple(parts), tuple(captured.values()))
            theory.declare(name, (source.sort, *(t.sort for t in captured)), sort)
            define = self._list_axioms if len(parts) == 1 else self._dict_axioms
            define(name, source.sort, sort, self.images[name])
            self._elsewhere(name, source.sort, self.images[name])
            if parts == [element] and condition != TRUE and source.sort == sort:
                theory.commute(name, tuple(captured.values()), sort, sorts=False)
                every = var("s", sort)
                whole = theory.call(name, every, *captured.values())
                theory.axiom(f"distinct {name}", [every, *captured.values()], implies(theory.distinct(every), theory.distinct(whole)), theory.distinct(whole))
            if len(parts) == 1 and condition == TRUE:
                self.arrows.column(name, source.sort, element, parts[0], tuple(captured.values()))
        if len(parts) == 1:
            self.choices.comprehension(name)
        return theory.call(name, source, *captured)

    def place(self, row: Val, x: Val, after: bool) -> Term:
        """`bisect_right(row, x)` if `after`, and `bisect_left(row, x)`."""
        found, elem = self.arrows.place(row, x, after), element(row.ty)
        assert elem is not None
        wanted = Val(var("wanted", found.args[1].sort), x.ty if begins(x.ty, elem) else elem)
        self.choices.search(Search(found.op, row.term.sort, elem, wanted, after))
        return found

    def keeps_order(self, name: str, table: str, pairs: bool) -> None:
        """`{k: e for k, v in d.items() if p}` has its keys in the order of `d`, so its columns are comprehensions over those of `d`."""
        if (name, table) in self._ordered:
            return
        self._ordered.add((name, table))
        theory, function, d = self.theory, self.images[name], var("d", table)
        keys, values = theory.on("keys", d), theory.on("values", d)
        source = theory.paired(keys, values) if pairs else keys
        whole = theory.call(name, source, *function.captured)
        for column, part in zip(("keys", "values"), function.parts, strict=True):
            term = theory.on(column, whole)
            raw, x, (condition, item) = theory.by_columns(source, function.x, (function.condition, part))
            listed = raw if condition == TRUE and item == x else self.image(raw, x, condition, (item,), term.sort)
            theory.axiom(f"{column}_in_order {name} {table}", [d, *function.captured], eq(term, listed), term)

    def follows_table(self, name: str, table: str, over: Literal["keys", "values", "pairs"]) -> None:
        """What becomes of a comprehension over a dictionary when one key goes or gets another value."""
        if (name, f"{over} {table}") in self._ordered:
            return
        self._ordered.add((name, f"{over} {table}"))
        theory, function, [item] = self.theory, self.images[name], self.images[name].parts
        key, value = theory.elements[theory.on("keys", var("d", table)).sort], theory.elements[theory.on("values", var("d", table)).sort]
        d, k, v = var("d", table), var("k", key), var("v", value)

        def source(m: Term) -> Term:
            keys, values = theory.on("keys", m), theory.on("values", m)
            return keys if over == "keys" else values if over == "values" else theory.paired(keys, values)

        def whole(s: Term) -> Term:
            return theory.call(name, s, *function.captured)

        def of(term: Term, its_value: Term) -> Term:
            x = function.x
            return substitute(term, {x: k if over == "keys" else its_value if over == "values" else theory.new(x.sort, (k, its_value))})

        def rule(label: str, bound: Sequence[Term], body: Term, pattern: Term) -> None:
            theory.axiom(f"{label} {name} {table}", [*bound, *function.captured], implies(theory.on("has", d, k), body), pattern)

        place, before, old = theory.on("place", d, k), whole(source(d)), theory.on("get", d, k)
        chosen, still = of(function.condition, old), of(function.condition, v)
        at = place if function.condition == TRUE else theory.length(whole(theory.take(source(d), place)))
        less, changed = whole(source(theory.on("without", d, k))), whole(source(theory.on("set", d, k, v)))
        there = and_((num(0) <= at, at < theory.length(before), eq(theory.at(before, at), of(item, old))))
        rule("without", [d, k], and_((implies(chosen, and_((there, eq(less, theory.without(before, at))))),
                                      implies(not_(chosen), eq(less, before)))), less)

        def replaced(after: Term, still: Term, new: Term) -> Term:
            added = theory.concat(theory.append(theory.take(before, at), new), theory.drop(before, at))
            return and_((
                implies(chosen, there),
                implies(and_((chosen, still)), eq(after, theory.update(before, at, new))),
                implies(and_((chosen, not_(still))), eq(after, theory.without(before, at))),
                implies(and_((not_(chosen), still)), and_((num(0) <= at, at <= theory.length(before), eq(after, added)))),
                implies(not_(or_((chosen, still))), eq(after, before))))

        if over != "keys":                                      # they stay as they are
            rule("set", [d, k, v], replaced(changed, still, of(item, v)), changed)
        its_key = None if over == "values" else function.x if over == "keys" else theory.part(function.x, 0)
        for change in changes(theory, function.captured, (function.condition, item)):
            if change.asked == (its_key,):
                after, still, new = (substitute(change.made(t), {change.key: k}) for t in (before, chosen, of(item, old)))
                rule(f"beside {change.name}", [d, k, *change.value], replaced(after, still, new), after)

    def _elsewhere(self, name: str, source: str, function: Image) -> None:
        """A comprehension stays the same if a dictionary or a set that it uses changes at a key that no element looks up."""
        theory, s, i = self.theory, var("s", source), var("i", INT)
        item, whole = theory.at(s, i), theory.call(name, s, *function.captured)
        for change in changes(theory, function.captured, (function.condition, *function.parts)):
            later, asked = change.made(whole), or_(tuple(eq(substitute(k, {function.x: item}), change.key) for k in change.asked))
            hit = quantify("exists", [i], and_((num(0) <= i, i < theory.length(s), asked)), [(item,)])
            theory.axiom(f"elsewhere {name} {change.name}", [s, *change.bound, *function.captured], or_((hit, eq(later, whole))), later)

    def _list_axioms(self, name: str, source: str, sort: str, function: Image) -> None:
        theory, x, condition, [item], captured = self.theory, function.x, function.condition, function.parts, function.captured
        s, t, i, j, n = var("s", source), var("t", source), var("i", INT), var("j", INT), var("n", INT)
        size, at = theory.length, theory.at

        def image(term: Term) -> Term:
            return theory.call(name, term, *captured)

        def of(term: Term, value: Term) -> Term:
            return substitute(term, {x: value})

        def within(index: Term, sequence: Term) -> Term:
            return and_((num(0) <= index, index < size(sequence)))

        def rule(label: str, bound: Sequence[Term], body: Term, *patterns: Term | tuple[Term, ...]) -> None:
            theory.axiom(f"{label} {name}", [*bound, *captured], body, *patterns)

        whole = image(s)
        rule("nil", [], eq(image(theory.nil(source)), theory.nil(sort)), image(theory.nil(source)))
        longer = theory.append(whole, item)
        rule("append", [s, x], implies(fits(source, x), eq(image(theory.append(s, x)), ite(condition, longer, whole))),
             image(theory.append(s, x)))
        rule("concat", [s, t], eq(image(theory.concat(s, t)), theory.concat(whole, image(t))), image(theory.concat(s, t)))
        if source != TEXT:
            self._change_axioms(name, source, function, image)
            first, last = image(theory.on("reversed", s)), theory.on("reversed", whole)
            rule("reversed", [s], eq(first, last), first, last)
        if value_of(item) is not None:
            rule("sum", [s], eq(theory.on("sum", whole), mul(item, size(whole))), theory.on("sum", whole))
        for m in dict.fromkeys(t.args[0] for t in subterms([condition, item]) if t.op.startswith("get.") and t.args[1] == x and t.args[0] in captured):
            keys = theory.on("keys", m)                         # in the form that it has if the dictionary is the source
            if keys.sort == source:
                columns, y, (kept, made) = theory.by_columns(keys, x, (condition, item))
                listed = columns if kept == TRUE and made == y else self.image(columns, y, kept, (made,), sort)
                rule(f"columns {m.op}", [], eq(image(keys), listed), image(keys))
        if condition == TRUE:
            rule("len", [s], eq(size(whole), size(s)), whole)
            rule("at", [s, i], implies(within(i, s), eq(at(whole, i), of(item, at(s, i)))), at(whole, i))
            rule("take", [s, n], implies(and_((num(0) <= n, n <= size(s))), eq(theory.take(whole, n), image(theory.take(s, n)))),
                 theory.take(whole, n))
            y = var("y", item.sort)
            rule("kept", [s, i, y], implies(within(i, s), theory.contains(whole, of(item, at(s, i)))),
                 (theory.contains(whole, y), at(s, i)))
            return
        rule("len", [s], size(whole) <= size(s), whole)
        # The length depends on the condition only, so it is the same for all lists that select alike.
        plain = theory.sort(ListOf(INTEGER)) if source == TEXT else source
        same = [size(self.image(s, x, condition, (x,), plain))] if item != x \
            else [theory.on("count", s, one) for one in captured if source != TEXT and condition in (eq(x, one), eq(one, x))]
        for other in same:
            rule("size", [s], eq(size(whole), other), size(whole))
        chosen = quantify("exists", [j], and_((within(j, s), of(condition, at(s, j)))), [(at(s, j),)])
        rule("none", [s], or_((eq(whole, theory.nil(sort)), chosen)), whole)
        # The places that the elements come from, in the same order.
        theory.declare(f"from.{name}", (source, *(c.sort for c in captured), INT), INT)
        here, there = (theory.call(f"from.{name}", s, *captured, k) for k in (i, j))
        rule("origin", [s, i], implies(within(i, whole), and_((within(here, s), of(condition, at(s, here)), eq(at(whole, i), of(item, at(s, here)))))), at(whole, i))
        theory.axiom(f"places {name}", [s, i, j, *captured], implies(and_((num(0) <= i, i < j, j < size(whole))), here < there), (here, there), late=True)
        rule("kept", [s, j], implies(and_((within(j, s), of(condition, at(s, j)))), theory.contains(whole, of(item, at(s, j)))),
             (whole, at(s, j)))
        # If the condition holds for one element only, this is its place.
        theory.declare(f"only.{name}", (source, *(c.sort for c in captured)), INT)
        single = or_((eq(j, theory.call(f"only.{name}", s, *captured)), num(2) <= size(whole)))
        theory.axiom(f"single {name}", [s, j, *captured], implies(and_((within(j, s), of(condition, at(s, j)))), single), (size(whole), at(s, j)), late=True)

    def _change_axioms(self, name: str, source: str, function: Image, image: Callable[[Term], Term]) -> None:
        """What becomes of the list if one element of the source changes or goes. With a condition, only the sum and the length are described."""
        theory, x, condition, [item], captured = self.theory, function.x, function.condition, function.parts, function.captured
        s, i, j = var("s", source), var("i", INT), var("j", INT)
        changed, inside = image(theory.update(s, i, x)), and_((num(0) <= i, i < theory.length(s)))
        if condition == TRUE:
            theory.axiom(f"update {name}", [s, i, x, *captured], implies(inside, eq(changed, theory.update(image(s), i, item))), changed)

        def described(label: str, measure: Callable[[Term], Term], share: Term) -> None:
            before, total = substitute(share, {x: theory.at(s, i)}), measure(image(s))
            if condition != TRUE:
                theory.axiom(f"{label}_update {name}", [s, i, x, *captured], implies(inside, eq(measure(changed), total - before + share)), measure(changed))
            front, back = measure(image(theory.take(s, i))), measure(image(theory.drop(s, j)))
            theory.axiom(f"{label}_cut {name}", [s, i, j, *captured], implies(and_((inside, eq(j, i + 1))), eq(front + before + back, total)), (front, back))

        described("size", theory.length, ite(condition, num(1), num(0)))
        if item.sort == INT:
            described("sum", lambda t: theory.on("sum", t), ite(condition, item, num(0)))

    def _dict_axioms(self, name: str, source: str, sort: str, function: Image) -> None:
        theory, x, condition, (key, value), captured = \
            self.theory, function.x, function.condition, function.parts, function.captured
        s, t, i, k = var("s", source), var("t", source), var("i", INT), var("k", key.sort)
        size, at = theory.length, theory.at

        def image(term: Term) -> Term:
            return theory.call(name, term, *captured)

        def rule(label: str, bound: Sequence[Term], body: Term, *patterns: Term | tuple[Term, ...]) -> None:
            theory.axiom(f"{label} {name}", [*bound, *captured], body, *patterns)

        whole, item = image(s), at(s, i)
        inside = and_((num(0) <= i, i < size(s), substitute(condition, {x: item})))
        its_key, its_value = (substitute(p, {x: item}) for p in (key, value))
        rule("nil", [], eq(image(theory.nil(source)), theory.call(f"empty.{sort}")), image(theory.nil(source)))
        appended = ite(condition, theory.on("set", whole, key, value), whole)
        rule("append", [s, x], implies(fits(source, x), eq(image(theory.append(s, x)), appended)), image(theory.append(s, x)))
        rule("concat", [s, t], eq(image(theory.concat(s, t)), theory.on("merged", whole, image(t))), image(theory.concat(s, t)))
        rule("len", [s], size(theory.on("keys", whole)) <= size(s), theory.on("keys", whole))
        if key == x:
            listed = s if condition == TRUE else self.image(s, x, condition, (x,), source)
            rule("keys", [s], implies(theory.distinct(s), eq(theory.on("keys", whole), listed)), theory.on("keys", whole))
            there, found = theory.on("has", whole, k), theory.on("get", whole, k)
            rule("has", [s, k], eq(there, and_((theory.contains(s, k), substitute(condition, {x: k})))), there)
            rule("get", [s, k], implies(there, eq(found, substitute(value, {x: k}))), found)
        origin = and_((inside, eq(its_key, k), eq(theory.on("get", whole, k), its_value)))
        rule("origin", [s, k], implies(theory.on("has", whole, k), quantify("exists", [i], origin, [(item,)])),
             theory.on("has", whole, k))
        rule("kept", [s, i], implies(inside, theory.on("has", whole, its_key)), (whole, item))
