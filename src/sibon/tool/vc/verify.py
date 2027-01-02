"""Verification of a module: the obligations of every function, and what the solver says about them."""
from __future__ import annotations

import ast
from collections import Counter
from collections.abc import Callable, Collection, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Literal

from sibon.tool.replay.failure import Counterexample
from sibon.tool.source import SourceFile, Span
from sibon.tool.surface.agree import complete, is_opaque
from sibon.tool.types.check import TypedModule
from sibon.tool.types.symbols import Function, defaults_of, field_defaults
from sibon.tool.types.ty import NONE, Cap, Exc, Record
from sibon.tool.vc.contracts import RESULT
from sibon.tool.vc.execute import Executor, Goal
from sibon.tool.vc.module import MODULE, Broken, Context
from sibon.tool.vc.rounds import loops, steps
from sibon.tool.vc.solver import Answer, patient, query, solve_all, used_marks
from sibon.tool.vc.state import Exit, State
from sibon.tool.vc.terms import FALSE, TRUE, Term, Unsupported, and_, conjuncts, eq, implies, not_, or_
from sibon.tool.vc.theory import Axiom, symbols_of
from sibon.tool.vc.values import Binding, Val

# trusted: assumed, and at least its contract makes sense. refuted: a call in CPython breaks some goal. unproved: some
# goal is not proved. unknown: only because the solver ran out of resources.
type Verdict = Literal["proved", "trusted", "refuted", "unproved", "unknown", "contradictory", "unsupported"]
ACCEPTED: frozenset[Verdict] = frozenset({"proved", "trusted"})
HARD = 6                                # goals of a file that the solver gets more resources for


@dataclass(frozen=True, slots=True)
class Obligations:
    function: str
    span: Span
    goals: tuple[Goal, ...] = ()
    axioms: tuple[Axiom, ...] = ()
    consistent: Goal | None = None          # the solver must not prove it: it says that nothing satisfies the contract
    assumed: tuple[Span, ...] = ()
    trusted: bool = False
    unsupported: str = ""


@dataclass(frozen=True, slots=True)
class Open:
    """A goal without a proof."""
    name: str
    goal: Goal
    status: Literal["refuted", "unproved", "unknown"]
    example: Counterexample | None = None
    view: View | None = None


@dataclass(frozen=True, slots=True)
class Fact:
    """What is known where a goal arises. `kind`: as in `Known`."""
    span: Span
    text: str
    kind: str
    open: str = ""                      # its name, if it is a goal without a proof itself
    sometimes: bool = False             # only on some of the ways that lead there


@dataclass(frozen=True, slots=True)
class View:
    """An explanation of an open goal."""
    left: tuple[str, ...]               # the parts of a conjunction that are open
    parts: int                          # how many it has
    facts: tuple[Fact, ...]             # in the order of the program
    more: int                           # how many are left out
    loops: tuple[int, ...] = ()         # the lines of the loops after which a class invariant is not known to hold


@dataclass(frozen=True, slots=True)
class Report:
    function: str
    span: Span
    verdict: Verdict
    open: tuple[Open, ...] = ()
    goals: int = 0
    assumed: tuple[Span, ...] = ()                  # `assume(...)` statements that the proof relies on
    relies_on: tuple[str, ...] = ()                 # functions whose contracts it uses, and that are not proved here
    defined_at: tuple[Span, ...] = ()               # where each function of `relies_on` is
    trusts: tuple[str, ...] = ()                    # the ones among them that are trusted or contain `assume(...)`
    reason: str = ""
    tried: int = 0                                  # runs of the function in the search for counterexamples
    raised: int = 0                                 # the ones that ended with an exception
    unfinished: str | None = None                   # a call that did not end in that search
    fails: Counterexample | None = None             # a call that fails at none of the open goals
    inferred: tuple[tuple[int, str], ...] = ()      # clauses that are not in the source, with the lines of their loops
    escapes: tuple[str, ...] = ()                   # the exceptions that it raises and that its contract does not declare
    ran: bool = False                               # its only run proves it
    bare: bool = False                              # nothing says what it returns or changes, so only errors are excluded
    parts: tuple[str, ...] = ()                     # helpers that are verified as a part of it, see `parts.py`
    part_of: tuple[str, ...] = ()                   # the functions that it is a part of, if that is its only proof
    broken: Broken = frozenset()                    # the class invariants that its loops break for a while
    conditional: tuple[str, ...] = ()               # goals whose proofs use an open one, if somebody asks for an explanation


def obligations(context: Context, only: Collection[str] | None = None) -> list[Obligations]:
    found = [_module_obligations(context)] if only is None or MODULE in only else []
    for name, fn in context.functions.items():
        if fn.origin is None and not is_opaque(fn.node) and (context.src.owns(fn.node) or complete(fn.node) is not None) and (only is None or name in only):
            found.append(_function_obligations(context, fn))
    return found


def _module_obligations(context: Context) -> Obligations:
    """Constants and defaults are evaluated when the module is imported. Those of other modules are proved with them."""
    module, own = context.module, context.src.owns
    nodes = [n for n in module.constant_nodes if own(n)]
    expressions = [n.value for n in nodes if n.value is not None]
    expressions += [d for fn in context.functions.values() for d in defaults_of(fn).values() if own(d)]
    classes = [r.node for r in module.records.values()] + [e.node for e in module.exceptions.values() if e.node is not None]
    expressions += [d for node in classes for d in field_defaults(node).values() if own(d)]
    executor = Executor(context, MODULE)
    span = Span(context.src.path, 1, 1, 1, 1)
    try:
        for node in nodes:
            if isinstance(node, ast.AnnAssign) and context.refinements.is_refined(node.annotation):
                assert isinstance(node.target, ast.Name)
                executor.prove("refinement", context.refinements.stated(node.annotation, context.constant(node.target.id)),
                               context.src.span(node.annotation), f"{node.target.id}: {context.shown(node.annotation)}")
        for expression in expressions:
            executor.defined(context.lowerer.formula(expression, {}), {})
        return Obligations(MODULE, span, tuple(executor.goals), tuple(context.axioms_for(MODULE, None)))
    except Unsupported as error:
        return Obligations(MODULE, span, unsupported=str(error))


def _function_obligations(context: Context, fn: Function) -> Obligations:
    context.restart()
    span = context.src.header(fn.node)
    try:
        if not fn.supported:
            raise Unsupported("this kind of function")
        executor = Executor(context, fn.name)
        start = _enter(context, executor, fn)
        if fn.trusted:
            _trust(context, executor, fn)
            consistent = Goal("consistent", span, fn.name, executor.now.facts, FALSE)
            return Obligations(fn.name, span, tuple(executor.goals), tuple(context.axioms_for(fn.name, None)), consistent, trusted=True)
        consistent = Goal("consistent", span, fn.name, start.facts, FALSE)
        with executor.sink() as exits:
            executor.block(context.lowerer.function(fn).body)
        if executor.state is not None:
            exits.append(Exit("return", executor.state, context.values.constant(None)))
        for exit_ in exits:
            _leave(context, executor, fn, exit_, span)
        given = {n: v for n, v in executor.entry.items() if isinstance(v, Val)} if fn.lemma else None
        axioms = context.axioms_for(fn.name, executor.measure, given)
        return Obligations(fn.name, span, tuple(executor.goals), tuple(axioms), consistent, tuple(executor.assumed))
    except Unsupported as error:
        return Obligations(fn.name, span, unsupported=str(error))


def _enter(context: Context, executor: Executor, fn: Function) -> State:
    """Any arguments that the contract allows."""
    contract = context.contract(fn.name)
    given: dict[str, Val] = {p.name: executor.fresh(p.name, p.ty) for p in fn.params}
    executor.entry = given
    nothing = {n: Val(context.theory.nil(context.theory.sort(h.ty)), h.ty) for n, h in context.histories(fn.name).items()}
    executor.state = State({**given, **nothing})
    for param in fn.params:
        executor.assume(context.parameter_condition(fn, param.name, given[param.name]))
    for clause in contract.requires:
        executor.defined(clause, given)
        fact = executor.formula(clause, given)
        executor.note(fact, clause.span, clause.text, "requires")
        executor.assume(fact)
    for declared in contract.raises:
        if declared.condition is not None:
            executor.defined(declared.condition, given)
    for clause in contract.decreases:
        executor.defined(clause, given)
    executor.measure = context.measure(executor, fn.name, given)
    executor.allow(fn)
    return executor.now


def _trust(context: Context, executor: Executor, fn: Function) -> None:
    """A contract without a proof has to be defined, and in the end some result has to satisfy it."""
    contract = context.contract(fn.name)
    given = {n: v for n, v in executor.entry.items() if isinstance(v, Val)}
    before = executor.now
    conditions = [(c, context.raise_condition(executor, fn.name, c, given)) for c in contract.raises]
    for clause, holds in conditions:
        if clause.then is not None:
            executor.state = before.knowing(holds)
            executor.defined(clause.then, given | {RESULT: executor.unknown("error", Exc(clause.exception))})
    executor.state = before
    if any(holds == TRUE for _, holds in conditions):
        return                                                  # it never returns
    executor.assume(*(not_(holds) for _, holds in conditions))
    result = executor.unknown("result", fn.result)
    executor.assume(context.result_condition(fn, result))
    env = given | {RESULT: result}
    for promise in contract.ensures:
        executor.defined(promise, env)
        executor.assume(executor.formula(promise, env, given))


def _leave(context: Context, executor: Executor, fn: Function, exit_: Exit, span: Span) -> None:
    """What the contract says about one way out."""
    contract = context.contract(fn.name)
    executor.catching = []
    executor.state = exit_.state
    entry = executor.entry
    env: dict[str, Binding] = {**entry, **{n: executor.now.env[n] for n in context.histories(fn.name)}}
    given = {n: v for n, v in entry.items() if isinstance(v, Val)}
    conditions = [(c, context.raise_condition(executor, fn.name, c, given)) for c in contract.raises]
    declared = [(c, holds) for c, holds in conditions if exit_.exception in context.raised_as(c)]
    if exit_.kind == "raise" and (not declared or all(c.condition is not None for c, _ in declared)):
        others = complete(fn.node)
        text = f"{exit_.exception} is raised only {f'if {others} raises it' if others else 'as declared'}" if declared else \
            f"{exit_.exception} is never raised by {others}" if others else f"{exit_.exception} is not declared by `raises`"
        executor.prove("raises", or_(holds for _, holds in declared), span, text)
    for param in fn.params:
        if param.mode == "mut":
            env[param.name] = executor.root(param.name)
            executor.prove("refinement", context.parameter_statement(fn, param.name, executor.root(param.name)), span, param.name)
    executor.intact_owner(span)
    for param, changed in zip(fn.params, context.changes(fn.name), strict=True):
        if param.mode == "mut":
            old, now = given[param.name], executor.root(param.name)
            for name in sorted(context.fields(param.ty) - changed):
                executor.prove("unchanged", executor.same(old, now, (name,)), span, f"{param.name}.{name} is unchanged")
    if exit_.kind == "raise":
        assert exit_.value is not None
        for chosen, holds in declared:
            if chosen.then is not None:
                before = executor.now
                executor.state = before.branch(holds) if chosen.condition is not None else before
                if executor.state is not None:
                    executor.establish("raises", chosen.then, {**env, RESULT: exit_.value})
                executor.state = before
            else:
                for text, claim in _unchanged(context, executor, fn):
                    executor.prove("raises", implies(holds, claim), span, f"{text} is unchanged when {chosen.exception} is raised; if it should change, say how in `then=`")
        return
    for missed, holds in conditions:
        if missed.condition is not None:
            executor.prove("raises", not_(holds), missed.condition.span, f"{missed.exception} is raised if {missed.condition.text}")
    assert exit_.value is not None
    result = context.values.coerce(exit_.value, fn.result) if fn.result != NONE else exit_.value
    executor.prove("refinement", context.refinements.stated(fn.node.returns, result), span, "the returned value")
    executor.assume(context.refinements.of_type(result))
    for clause in contract.ensures:
        executor.establish("postcondition", clause, {**env, RESULT: result})


def _unchanged(context: Context, executor: Executor, fn: Function) -> Iterator[tuple[str, Term]]:
    """That each part of the parameters has its value from the start."""
    for param in fn.params:
        if param.mode != "mut" or isinstance(param.ty, Cap):
            continue
        old, new = executor.entry[param.name], executor.root(param.name)
        assert isinstance(old, Val)
        if isinstance(param.ty, Record):
            for field in context.module.records[param.ty.name].fields:
                yield f"{param.name}.{field.name}", eq(context.values.field(new, field.name).term, context.values.field(old, field.name).term)
        else:
            yield param.name, eq(new.term, old.term)


def _assumes(context: Context, fn: Function) -> bool:
    return any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and context.module.vocabulary.get(n.func.id) == "assume"
               for n in ast.walk(fn.node))


def verify(src: SourceFile, typed: TypedModule, only: Collection[str] | None = None, ran: Collection[str] = (),
           wanted: Callable[[Goal], bool] | None = None, parts: Mapping[str, frozenset[str]] | None = None) -> list[Report]:
    """Verify a module that the earlier stages accept.

    `ran`: the functions that a run has proved. `wanted`: the goals that matter. `parts`: the helpers that are parts of functions.
    """
    context = Context(src, typed, parts=parts)
    chosen = {MODULE, *context.functions}.difference(ran) if only is None else {*only}
    reports = _reports(context, chosen.difference(typed.replaced), wanted)
    while again := {r.function: new for r in reports if (new := frozenset((o.goal.span, o.goal.every_round) for o in r.open if o.goal.every_round))}:
        context.broken |= {name: r.broken | again[name] for r in reports if (name := r.function) in again}
        others = {r.function: r for r in _reports(context, again, wanted)}
        reports = [others.get(r.function, r) for r in reports]
    within = {n: callers for n, callers in typed.replaced.items() if n in chosen}
    if ran or within:
        by_name = {r.function: r for r in reports}
        by_name |= {n: Report(n, src.header(context.functions[n].node), "proved", ran=True) for n in ran}
        by_name |= {n: Report(n, src.header(context.functions[n].node), "proved", part_of=callers) for n, callers in within.items()}
        reports = [by_name[n] for n in (MODULE, *context.functions) if n in by_name]
        reports = [replace(r, parts=tuple(sorted({*r.parts, *_replaced(r.function, typed.replaced)}))) for r in reports]
    return related(context, reports)


def _reports(context: Context, functions: Collection[str], wanted: Callable[[Goal], bool] | None) -> list[Report]:
    found = obligations(context, functions)
    if wanted is not None:
        found = [replace(item, goals=tuple(g for g in item.goals if g.every_round or wanted(g))) for item in found]
    goals = [(g, item.axioms) for item in found
             for g in (*item.goals, *((item.consistent,) if item.consistent is not None else ()))]
    answers = iter(decide(context, goals))
    reports = [_report(item, [next(answers) for _ in item.goals], next(answers) if item.consistent is not None else None)
               for item in found]
    return [replace(r, broken=context.broken[r.function]) if r.function in context.broken else r for r in reports]


def _replaced(function: str, replaced: Mapping[str, Sequence[str]]) -> Iterator[str]:
    """The functions whose calls are replaced in a function."""
    for name in (n for n, callers in replaced.items() if function in callers):
        yield name
        yield from _replaced(name, replaced)


def related(context: Context, reports: Sequence[Report]) -> list[Report]:
    """The reports with the functions that each proof relies on."""
    accepted = {r.function for r in reports if r.verdict in ACCEPTED}
    unproved = {n for n, fn in context.functions.items() if fn.trusted or _assumes(context, fn)}
    others = {r.function: {*r.part_of} or {n for n in context.reached(r.function) if context.functions[n].origin is None} - {r.function} for r in reports}
    relied = {f: tuple(sorted(names - accepted)) for f, names in others.items()}
    return [r if r.ran else replace(r, relies_on=relied[r.function], defined_at=tuple(context.src.span(context.functions[n].node) for n in relied[r.function]),
                    trusts=tuple(sorted(others[r.function] & unproved))) for r in reports]


def unproved(context: Context, only: Collection[str] | None, wanted: Callable[[Goal], bool],
             among: Collection[tuple[str, str]] | None = None) -> set[tuple[str, str]]:
    """The functions and the names of their goals that the solver does not prove."""
    found = {key: goal for key, goal in _chosen(context, only, wanted).items() if among is None or key in among}
    return {key for key, answer in zip(found, decide(context, [*found.values()]), strict=True) if answer != "proved"}


def evidence(context: Context, only: Collection[str] | None, wanted: Callable[[Goal], bool],
             among: Collection[tuple[str, str]] | None = None) -> dict[tuple[str, str], tuple[Goal, frozenset[str] | None]]:
    """The class invariants that the proof of each goal uses, or None without a proof."""
    found = {key: goal for key, goal in _chosen(context, only, wanted).items() if among is None or key in among}
    marks = context.refinements.names
    parts = [(key, (*goal.facts, *claims[:n]), claim, axioms) for key, (goal, axioms) in found.items()
             for claims in (conjuncts(goal.claim),) for n, claim in enumerate(claims)]
    used = used_marks([query(context.theory, facts, claim, axioms, marks=marks) for _, facts, claim, axioms in parts])
    left = [i for i, names in enumerate(used) if names is None]
    for i, names in zip(left, used_marks([query(context.theory, *parts[i][1:], "unproved", marks=marks) for i in left]), strict=True):
        used[i] = names
    result: dict[tuple[str, str], tuple[Goal, frozenset[str] | None]] = {key: (goal, frozenset()) for key, (goal, _) in found.items()}
    for (key, *_), names in zip(parts, used, strict=True):
        goal, known = result[key]
        result[key] = goal, None if known is None or names is None else known | names
    return result


def _chosen(context: Context, only: Collection[str] | None, wanted: Callable[[Goal], bool]) -> dict[tuple[str, str], tuple[Goal, Sequence[Axiom]]]:
    found: dict[tuple[str, str], tuple[Goal, Sequence[Axiom]]] = {}
    for item in obligations(context, only):
        if item.unsupported and only is None:
            raise Unsupported(item.unsupported)
        goals = [g for g in item.goals if wanted(g)]
        found |= {(item.function, name): (goal, item.axioms) for name, goal in zip(goal_names(goals), goals, strict=True)}
    return found


def look_inside(src: SourceFile, typed: TypedModule, reports: Sequence[Report], waiting: Callable[[Report], bool]) -> list[Report]:
    """Try the open goals of some functions again with what the bodies of the functions that they call do."""
    names = {r.function for r in reports if waiting(r)}
    if not names:
        return [*reports]
    context = Context(src, typed, deep=True, parts={r.function: frozenset(r.parts) for r in reports}, broken={r.function: r.broken for r in reports})
    found = {item.function: item for item in obligations(context, names) if not item.unsupported}
    same: dict[tuple[str, str], tuple[Goal, Sequence[Axiom]]] = {}
    for report in reports:
        if (item := found.get(report.function)) is not None and waiting(report):
            goals = dict(zip(goal_names(item.goals), item.goals, strict=True))
            same |= {(report.function, o.name): (goal, item.axioms) for o in report.open
                     if (goal := goals.get(o.name)) is not None and (goal.span, goal.text) == (o.goal.span, o.goal.text)}
    answers = _patiently(context, [*same.values()], decide(context, [*same.values()]))
    proved = {key for key, answer in zip(same, answers, strict=True) if answer == "proved"}
    result: list[Report] = []
    for report in reports:
        left = tuple(o for o in report.open if (report.function, o.name) not in proved)
        result.append(replace(report, open=left, verdict=report.verdict if left else "proved"))
    return result


def _patiently(context: Context, goals: Sequence[tuple[Goal, Sequence[Axiom]]], answers: Sequence[Answer]) -> list[Answer]:
    """Give the solver more resources for some of the goals that exhausted it, also without the general facts about later values."""
    hard = [i for i, answer in enumerate(answers) if answer == "unknown"][:HARD]
    asked = [(i, patient(query(context.theory, facts, goals[i][0].claim, goals[i][1]))) for i in hard
             for facts in dict.fromkeys((goals[i][0].facts, context.theory.before_changes(goals[i][0].facts, goals[i][0].claim)))]
    proved = {i for (i, _), answer in zip(asked, solve_all([text for _, text in asked]), strict=True) if answer == "proved"}
    return ["proved" if i in proved else answer for i, answer in enumerate(answers)]


def decide(context: Context, goals: Sequence[tuple[Goal, Sequence[Axiom]]]) -> list[Answer]:
    """Decide every goal, first together with others that have the same facts."""
    groups = [g for g in _groups(goals) if len(g) > 1]
    together = solve_all([query(context.theory, goals[g[0]][0].facts, and_(goals[i][0].claim for i in g), goals[g[0]][1]) for g in groups])
    proved = {i for group, answer in zip(groups, together, strict=True) if answer == "proved" for i in group}
    left = iter(_one_by_one(context, [g for i, g in enumerate(goals) if i not in proved]))
    return ["proved" if i in proved else next(left) for i in range(len(goals))]


def _groups(goals: Sequence[tuple[Goal, Sequence[Axiom]]]) -> list[list[int]]:
    """Neighbours of which each has the facts of the one before it, and perhaps its claim: what one way out of a function has to satisfy.

    The first facts are among those of the others, so what follows from them is proved for all. A claim with a quantifier stays
    alone, because the solver handles it better as the only one.
    """
    groups: list[list[int]] = []
    for i, (goal, axioms) in enumerate(goals):
        if i and not goal.claim.bound:
            before, same = goals[i - 1]
            known = len(before.facts)
            if same is axioms and not before.claim.bound and goal.span == before.span and goal.kind == before.kind and goal.facts[:known] == before.facts \
                    and {*goal.facts[known:]}.issubset(conjuncts(before.claim)):
                groups[-1].append(i)
                continue
        groups.append([i])
    return groups


def _one_by_one(context: Context, goals: Sequence[tuple[Goal, Sequence[Axiom]]]) -> list[Answer]:
    """If the solver finds no proof of a conjunction, it gets the parts, each with the ones before it."""
    answers = _decide(context, [(g.facts, g.claim, axioms) for g, axioms in goals])
    parts = {i: conjuncts(goals[i][0].claim) for i, answer in enumerate(answers) if answer != "proved"}
    again = [(i, ((*goals[i][0].facts, *claims[:n]), claim, goals[i][1]))
             for i, claims in parts.items() if len(claims) > 1 for n, claim in enumerate(claims)]
    found: dict[int, list[Answer]] = {}
    for (i, _), answer in zip(again, _decide(context, [part for _, part in again]), strict=True):
        found.setdefault(i, []).append(answer)
    for i, each in found.items():
        if all(a == "proved" for a in each):
            answers[i] = "proved"
    return answers


def _decide(context: Context, claims: Sequence[tuple[Sequence[Term], Term, Sequence[Axiom]]], depth: int = 2) -> list[Answer]:
    """Whether the facts imply each claim. Comprehensions are also compared round by round, and `depth` more times their sources."""
    answers = _attempts(context, claims)
    _compare_loops(context, claims, answers, depth)
    smaller = [(i, (*step, axioms)) for i, (facts, claim, axioms) in enumerate(claims) if depth and answers[i] != "proved"
               for step in steps(context, facts, claim, axioms)]
    if not smaller:
        return answers
    missing = {i for (i, _), answer in zip(smaller, _decide(context, [s for _, s in smaller], depth - 1), strict=True) if answer != "proved"}
    return ["proved" if i in {i for i, _ in smaller} - missing else answer for i, answer in enumerate(answers)]


def _compare_loops(context: Context, claims: Sequence[tuple[Sequence[Term], Term, Sequence[Axiom]]], answers: list[Answer], depth: int) -> None:
    """Prove that loops compute the same, and with that what has no proof yet."""
    found = [(i, same, steps_) for i, (facts, claim, axioms) in enumerate(claims) if depth and answers[i] != "proved"
             for same, steps_ in loops(context, facts, claim, axioms)]
    each = iter(_decide(context, [(*step, claims[i][2]) for i, _, steps_ in found for step in steps_], depth - 1) if found else [])
    known: dict[int, list[Term]] = {}
    for i, same, steps_ in found:
        if all([next(each) == "proved" for _ in steps_]):
            known.setdefault(i, []).append(same)
    again = [((*claims[i][0], *equations), *claims[i][1:]) for i, equations in known.items()]
    for i, answer in zip(known, _decide(context, again, depth - 1) if again else [], strict=True):
        if answer == "proved":
            answers[i] = answer


@dataclass(frozen=True, slots=True)
class Attempt:
    """A way to ask for a goal that exhausted the solver: with fewer facts or axioms, or with another order of the search.

    `facts`: all; `near`, those without functions that the claim does not mention; `settled`, those without general ones about values that
    the function computed; `fields`, those without the fields that the claim does not depend on. `axioms`: all; `own`, those without
    functions that the claim does not mention; `outer`, without the definitions of those functions; `plain`, without the induction
    hypothesis for all smaller arguments. For the others see `query`.
    """
    facts: Literal["all", "near", "settled", "fields"]
    axioms: Literal["all", "own", "outer", "plain"] = "all"
    late: bool = True
    pairs: bool = True
    cautious: bool = False
    multiply: bool = True
    unfold: bool = True


# No single one proves more than half of the goals of the corpus that need one. Together these prove all that some attempt proves, most of them
# in two ways. The first ones are short.
ROUNDS = (
    (Attempt("near", "own"), Attempt("near", "own", cautious=True), Attempt("fields", pairs=False), Attempt("settled", multiply=False),
     Attempt("all", late=False, pairs=False, cautious=True, multiply=False)),
    (Attempt("all"), Attempt("settled"), Attempt("settled", late=False, cautious=True), Attempt("settled", "outer", late=False, pairs=False, cautious=True),
     Attempt("all", "outer", pairs=False), Attempt("all", "plain", late=False, cautious=True), Attempt("all", unfold=False)),
)


def _attempts(context: Context, claims: Sequence[tuple[Sequence[Term], Term, Sequence[Axiom]]]) -> list[Answer]:
    """Whether the facts imply each claim. A goal without a proof gets a second attempt, see `query`, and if the solver runs out of resources
    several others.
    """
    theory = context.theory
    answers = solve_all([query(theory, facts, claim, axioms) for facts, claim, axioms in claims])
    weak = [i for i, answer in enumerate(answers) if answer == "unproved"]
    for i, answer in zip(weak, solve_all([query(theory, *claims[i], "unproved") for i in weak]), strict=True):
        answers[i] = answer
    for attempts in ROUNDS:
        asked = [(i, text) for i, answer in enumerate(answers) if answer == "unknown" for text in _asked(context, attempts, *claims[i])]
        for (i, _), answer in zip(asked, solve_all([text for _, text in asked]), strict=True):
            if answer == "proved":
                answers[i] = answer
    return answers


def _asked(context: Context, attempts: Sequence[Attempt], facts: Sequence[Term], claim: Term, axioms: Sequence[Axiom]) -> list[str]:
    theory = context.theory
    related = theory.focus(claim)
    found: dict[str, None] = {}
    for a in attempts:
        some, rules = facts, axioms
        match a.facts:
            case "near":
                some = [f for f in facts if related(f)]
            case "settled":
                some = theory.before_changes(facts, claim)
            case "fields":
                some, rules = theory.only_fields(facts, axioms, _used(axioms, claim))
            case "all":
                pass
        match a.axioms:
            case "own":
                rules = [r for r in rules if related(r.formula)]
            case "outer":
                rules = _outermost(rules, claim)
            case "plain":
                rules = [r for r in rules if not r.extra]
            case "all":
                pass
        found[query(theory, some, claim, rules, "unknown" if a.late else None, unfold=a.unfold, multiply=a.multiply, pairs=a.pairs,
                    cautious=a.cautious)] = None
    return [*found]


def _used(axioms: Sequence[Axiom], claim: Term) -> set[str]:
    """The symbols of a claim and of the definitions of the functions that it calls, also through others."""
    known = {*symbols_of([claim])}
    left = [a for a in axioms if a.label.startswith("definition ")]
    while found := [a for a in left if any(needs <= known for needs in a.needs)]:
        known.update(*(symbols_of([a.formula]) for a in found))
        left = [a for a in left if a not in found]
    return known


def _outermost(axioms: Sequence[Axiom], claim: Term) -> list[Axiom]:
    """The axioms without the definitions of functions that the claim does not mention itself. About those only the contracts are known,
    and when a model refuses a call, because that guards what the contracts say.
    """
    mentioned = symbols_of([claim])
    return [a for a in axioms if not a.label.startswith(("definition ", "parts "))
            or any(name in mentioned or name.endswith("%refused") for needs in a.needs for name in needs if name.startswith("fn."))]


def goal_names(goals: Sequence[Goal]) -> list[str]:
    """Names that stay the same when other kinds of goals come and go: `postcondition#2`."""
    counts: Counter[str] = Counter()
    names: list[str] = []
    for goal in goals:
        kind = goal.kind.replace(" ", "-")
        counts[kind] += 1
        names.append(f"{kind}#{counts[kind]}")
    return names


def _report(item: Obligations, answers: Sequence[Answer], consistent: Answer | None) -> Report:
    if item.unsupported:
        return Report(item.function, item.span, "unsupported", reason=item.unsupported)
    left = tuple(Open(n, g, a) for n, g, a in zip(goal_names(item.goals), item.goals, answers, strict=True) if a != "proved")
    verdict: Verdict = "contradictory" if consistent == "proved" else ("trusted" if item.trusted else "proved") if not left else \
        "unproved" if any(o.status == "unproved" for o in left) else "unknown"
    reason = "" if verdict != "contradictory" else "no result satisfies its contract" if item.trusted \
        else "its preconditions exclude every argument"
    return Report(item.function, item.span, verdict, left, len(item.goals), item.assumed, reason=reason)
