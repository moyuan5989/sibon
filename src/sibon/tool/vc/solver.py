"""Goals as SMT-LIB text, and the Z3 process that decides them."""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
from collections.abc import Generator, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from contextvars import ContextVar
from functools import partial
from pathlib import Path
from typing import TYPE_CHECKING, Literal

from sibon.tool.vc.cache import Cache, empty, opened
from sibon.tool.vc.examples import instances, rows
from sibon.tool.vc.terms import (
    INT, Printer, Term, app, conjuncts, eq, implies, is_product, not_, num, numbered, offset, quantify, rewrite, substitute, subterms, symbol,
    uses, var, variables,
)
from sibon.tool.vc.theory import UNFOLDINGS, Axiom, Theory

if TYPE_CHECKING:
    from typing_extensions import TypeIs

# proved: the negation is unsatisfiable. unproved: the solver ran out of ideas. unknown: it ran out of resources.
type Answer = Literal["proved", "unproved", "unknown"]

RESOURCES = 4_000_000                       # the same on every machine, unlike a time limit
SECONDS = 60                                # only against a solver that does not count its resources
LONGER = 8                                  # times as much, for the last attempt
_PREAMBLE = f"""(set-option :auto_config false)
(set-option :smt.mbqi false)
(set-option :rlimit {RESOURCES})
"""
# Of the methods for products of unknowns, this one takes the most, and most goals do without it.
_CHEAPER = "(set-option :smt.arith.nl.grobner false)\n"
_CAUTIOUS = "(set-option :smt.qi.eager_threshold 4)\n"     # instances of instances wait longer
PRODUCT = "times.Int"                         # a product of two unknowns, for a solver that is not to multiply them


class SolverMissing(Exception):
    """Z3 is not installed."""


def find_solver() -> str:
    beside = Path(sys.executable).with_name("z3")
    found = str(beside) if beside.exists() else shutil.which("z3")
    if found is None:
        raise SolverMissing("Z3 is needed to check proofs; install the package `z3-solver`")
    return found


def query(theory: Theory, facts: Sequence[Term], claim: Term, extra: Sequence[Axiom], before: Answer | None = None,
          *, unfold: bool = True, multiply: bool = True, pairs: bool = True, cautious: bool = False, marks: Mapping[Term, str] | None = None) -> str:
    """A script that is unsatisfiable exactly if the facts imply the claim.

    `before`: what a first attempt gave. After "unknown" the solver does without its most expensive method, after
    "unproved" facts also apply to the calls that come from unfolding a definition. `unfold`: whether the solver can use
    the definitions of recursive functions; without them it depends on lemmas. `multiply`: whether it knows what the product
    of two unknowns is. `pairs`: whether it knows that every two elements of a sorted list are in order. `cautious`: another
    order of the search, which finds other proofs. `marks`: names for some of the facts. The solver then says which of them its proof uses.
    """
    named = {i: f"{marks[fact]}!{i}" for i, fact in enumerate(facts) if fact in marks} if marks is not None else {}
    assertions = [*facts, *_opposite(claim)]
    if before == "unproved":
        assertions = [_unfolded_too(theory, t) for t in assertions]
    if unfold:
        assertions += instances(theory, assertions, extra)
    assertions += rows(theory, assertions)
    assertions += [theory.mention(t) for t in dict.fromkeys((*_hidden(theory, assertions), *_at_the_ends(claim)))]
    axioms, _ = theory.relevant(assertions, extra, unfold=unfold, late=before is not None)
    axioms = [a for a in axioms if pairs or not a.pairs]
    terms = [*(a.formula for a in axioms), *assertions]
    printer = _Printer()
    if not multiply:
        terms = [rewrite(t, _product) for t in terms]
        if any(name.startswith("floor") for t in terms for name in uses(t).symbols):
            terms = [*terms, *MULTIPLES]
    names = {len(axioms) + i: symbol(name) for i, name in named.items()}
    if marks is not None:
        return "(set-option :produce-unsat-cores true)\n" + _PREAMBLE + _declarations(theory, terms, printer) \
            + "".join(f"(assert (! {printer.text(t)} :named {names[i]}))\n" if i in names else f"(assert {printer.text(t)})\n" for i, t in enumerate(terms)) \
            + "(check-sat)\n(get-unsat-core)\n"
    return _PREAMBLE + (_CHEAPER if before == "unknown" else "") + (_CAUTIOUS if cautious else "") + _declarations(theory, terms, printer) \
        + ("" if multiply else f"(declare-fun {PRODUCT} (Int Int) Int)\n") + "".join(f"(assert {printer.text(t)})\n" for t in terms) + "(check-sat)\n(get-info :reason-unknown)\n"


def patient(text: str) -> str:
    """The same query with more resources."""
    return text.replace(f":rlimit {RESOURCES})", f":rlimit {LONGER * RESOURCES})", 1)


def _unfolded_too(theory: Theory, fact: Term) -> Term:
    """The fact, where a pattern with `f` also matches the calls of `f` that can be unfolded less often."""
    known = theory.about(fact)
    if known.unfolded is not None:
        return known.unfolded
    done: dict[Term, Term] = {}

    def visit(t: Term) -> Term:
        if t.kind == "var" or not t.args:
            return t
        if t not in done:
            patterns = list(t.patterns)
            for depth in range(UNFOLDINGS - 1, -1, -1):
                rule = partial(_less, theory, depth)
                lower = [tuple(rewrite(p, rule) for p in pattern) for pattern in t.patterns]
                patterns += [p for p in lower if p not in patterns]
            done[t] = Term(t.op, tuple(visit(a) for a in t.args), t.sort, t.kind, t.bound, tuple(patterns))
        return done[t]

    known.unfolded = visit(fact)
    return known.unfolded


def _multiples() -> tuple[Term, ...]:
    """What dividing a product gives. The product is only a name, so patterns can contain it."""
    q, d = var("q", INT), var("d", INT)
    product = Term(PRODUCT, (q, d), INT)
    parts = (Term("floordiv", (product, d), INT), q), (Term("floormod", (product, d), INT), num(0))
    return tuple(quantify("forall", [q, d], implies(not_(eq(d, num(0))), eq(part, value)), [(part,)]) for part, value in parts)


MULTIPLES = _multiples()


def _product(term: Term) -> Term | None:
    return Term(PRODUCT, term.args, INT) if is_product(term) else None


def _less(theory: Theory, depth: int, call: Term) -> Term | None:
    name = f"{call.op}.{depth}"
    return Term(name, call.args, call.sort) if call.op.startswith("fn.") and name in theory.functions else None


def _opposite(claim: Term) -> list[Term]:
    """The claim is false, with constants for the values for which it is.

    Z3 would find the constants too, but only afterwards: the terms with them would stay hidden below other quantifiers.
    """
    found: list[Term] = []
    while claim.kind == "forall" or claim.op == "=>" and claim.kind == "app":
        if claim.kind == "forall":
            claim = substitute(claim.args[0], {v: app(f"{v.op}@any!{len(found)}", (), v.sort) for v in claim.bound})
        else:
            found += conjuncts(claim.args[0])
            claim = claim.args[1]
    return [*found, *(not_(p) for p in (claim.args if claim.op == "or" and claim.kind == "app" else (claim,)))]


def _hidden(theory: Theory, assertions: Sequence[Term]) -> list[Term]:
    """The closed terms that Z3 does not match triggers against: those below quantifiers, and those in the definition
    of a constant, which it replaces by the definition, also below quantifiers."""
    return list(dict.fromkeys(t for assertion in assertions for t in _hidden_in(theory, assertion)))


def _hidden_in(theory: Theory, assertion: Term) -> tuple[Term, ...]:
    known = theory.about(assertion)
    if known.hidden is not None:
        return known.hidden
    known.hidden = theory.below_quantifiers(assertion, assertion.op == "=" and assertion.args[0].sort == INT and not all(a.args for a in assertion.args))
    return known.hidden


def _at_the_ends(claim: Term) -> list[Term]:
    """The patterns of the quantifiers in a claim, for the first and the last number of a range.

    A step of a loop adds one number to a range, and often nothing else says to look at it.
    """
    found: dict[Term, None] = {}
    for term in subterms([claim]):
        for x in term.bound:
            body = term.args[0]
            uses = [t for pattern in term.patterns for t in pattern if variables(t) == (x,)]
            for end in _ends(x, body.args[0] if body.op == "=>" else body) if uses else ():
                found.update(dict.fromkeys(substitute(t, {x: end}) for t in uses))
    return list(found)


def _ends(x: Term, guard: Term) -> list[Term]:
    """The closed bounds of `x` in a conjunction, both inclusive."""
    found: list[Term] = []
    for fact in conjuncts(guard):
        if fact.op not in ("<=", "<"):
            continue
        low, high = fact.args
        strict = int(fact.op == "<")
        for side, other, inwards in ((high, low, strict), (low, high, -strict)):
            place = offset(side, x)
            if place is not None and not variables(other) and not variables(place[1]):
                sign, rest = place
                end = other + inwards
                found.append(end - rest if sign == 1 else rest - end)
    return found


class _Printer(Printer):
    """What has a number gets it by its first use, so that an edit elsewhere does not change a query."""

    def __init__(self) -> None:
        super().__init__()
        self.count = 0

    def name(self, name: str) -> str:
        helper, dot, owner = name.partition(".image.")
        if name not in self.names and dot and helper:               # `from.image.3` belongs to `image.3`
            self.names[name] = symbol(f"{helper}.{self.name(f'image.{owner}')}")
        elif name not in self.names and numbered(name):
            self.count += 1
            kind, separator, _ = name.partition("!" if "!" in name else ".")
            self.names[name] = symbol(f"{kind}{separator}{self.count}")
        return super().name(name)


def _declarations(theory: Theory, terms: Sequence[Term], printer: Printer) -> str:
    functions: dict[str, tuple[tuple[str, ...], str]] = {}
    constants: dict[str, str] = {}
    sorts: dict[str, None] = {}
    constructors = {c.name for cases in theory.datatypes.values() for c in cases}

    def use(sort: str) -> None:
        if sort in sorts:
            return
        sorts[sort] = None
        for case in theory.datatypes.get(sort, ()):
            for _, inner in case.fields:
                use(inner)

    for used in map(uses, reversed(terms)):    # as `subterms` does
        for sort in used.sorts:
            use(sort)
        for name, constant in used.symbols.items():
            if name in theory.functions:
                functions.setdefault(name, theory.functions[name])
            elif constant is not None and name not in constructors:
                constants.setdefault(name, constant)
    for args, result in functions.values():
        for sort in (*args, result):
            use(sort)
    lines = [f"(declare-sort {symbol(s)} 0)" for s in sorted(sorts) if s in theory.elements or s in theory.maps or s in theory.sets
             or s in theory.arrows or s in theory.abstract]
    data = [s for s in sorted(sorts) if s in theory.datatypes]
    if data:
        shapes = " ".join("(" + " ".join(
            "(" + " ".join([symbol(c.name), *(f"({symbol(f)} {symbol(s)})" for f, s in c.fields)]) + ")"
            for c in theory.datatypes[sort]) + ")" for sort in data)
        lines.append(f"(declare-datatypes ({' '.join(f'({symbol(s)} 0)' for s in data)}) ({shapes}))")
    lines += [f"(declare-fun {printer.name(n)} ({' '.join(symbol(a) for a in args)}) {symbol(result)})"
              for n, (args, result) in functions.items()]
    lines += [f"(declare-const {printer.name(n)} {symbol(sort)})" for n, sort in constants.items()]
    return "\n".join(lines) + "\n"


class QueryError(Exception):
    """Z3 rejects the text of a query, which is a defect of this package."""


def solve(text: str) -> Answer:
    """Run Z3 on a script. A crash of the solver proves nothing."""
    return run(text)[0]


def run(text: str) -> tuple[Answer, bool]:
    """The answer, and whether the solver would give it again: a crash and a timeout depend on the machine."""
    try:
        done = subprocess.run([find_solver(), "-in", "-smt2"], input=text, capture_output=True, text=True, timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return "unknown", False
    lines = done.stdout.splitlines()
    error = next((line for line in lines if line.startswith("(error")), None)
    if error is not None:
        if any(word in error for word in ("declar", "unknown constant", "unknown sort", "parse", "unexpected", "invalid", "mismatch")):
            raise QueryError(error)
        return "unknown", False
    if done.returncode != 0 or not lines:
        return "unknown", False
    if lines[0] == "unsat":
        return "proved", True
    return "unproved" if lines[0] == "sat" or "incomplete" in done.stdout else "unknown", True


def used_marks(texts: Sequence[str]) -> list[frozenset[str] | None]:
    """For each query with marks: the ones that a proof uses, or None without a proof."""
    def used(text: str) -> frozenset[str] | None:
        try:
            done = subprocess.run([find_solver(), "-in", "-smt2"], input=text, capture_output=True, text=True, timeout=SECONDS, check=False)
        except subprocess.TimeoutExpired:
            return None
        answer, _, core = done.stdout.partition("\n")
        if answer != "unsat" or done.returncode != 0 or "(error" in core:
            return None
        return frozenset(name.strip("|").rpartition("!")[0] for name in core.strip().strip("()").split())

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(used, texts))


_cache: ContextVar[Cache | None] = ContextVar("_cache", default=None)


@contextmanager
def remembering() -> Generator[None]:
    """Use the answers of earlier runs, and keep the new ones."""
    version = subprocess.run([find_solver(), "--version"], capture_output=True, text=True, check=False).stdout
    with opened(version) as cache:
        token = _cache.set(cache)
        try:
            yield
        finally:
            _cache.reset(token)


@contextmanager
def asking_once() -> Generator[None]:
    """Remember answers until the end of a run, if nobody remembers them for longer."""
    if _cache.get() is not None:
        yield
        return
    with empty() as cache:
        token = _cache.set(cache)
        try:
            yield
        finally:
            _cache.reset(token)


def solve_all(texts: Sequence[str]) -> list[Answer]:
    cache = _cache.get()
    found: dict[str, Answer] = {}
    if cache is not None:
        found.update((text, answer) for text, answer in cache.find(dict.fromkeys(texts)).items() if _is_answer(answer))
    left = [text for text in dict.fromkeys(texts) if text not in found]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        new = dict(zip(left, pool.map(run, left), strict=True))
    if cache is not None:
        cache.add({text: answer for text, (answer, lasting) in new.items() if lasting})
    found.update((text, answer) for text, (answer, _) in new.items())
    return [found[text] for text in texts]


def _is_answer(text: str) -> TypeIs[Answer]:
    return text in ("proved", "unproved", "unknown")
