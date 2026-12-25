"""Goals as SMT-LIB text, and the Z3 process that decides them."""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
from collections.abc import Callable, Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Literal

from adder.tool.vc.terms import BOOL, FALSE, TRUE, Term, not_, smt, subterms, symbol, value_of, variables
from adder.tool.vc.theory import Axiom, Theory

# proved: the negation is unsatisfiable. unproved: the solver ran out of ideas. unknown: it ran out of resources.
type Answer = Literal["proved", "unproved", "unknown"]

RESOURCES = 4_000_000                       # the same on every machine, unlike a time limit
SECONDS = 60                                # only against a solver that does not count its resources
_PREAMBLE = f"""(set-option :auto_config false)
(set-option :smt.mbqi false)
(set-option :rlimit {RESOURCES})
"""


class SolverMissing(Exception):
    """Z3 is not installed."""


def find_solver() -> str:
    beside = Path(sys.executable).with_name("z3")
    found = str(beside) if beside.exists() else shutil.which("z3")
    if found is None:
        raise SolverMissing("Z3 is needed to check proofs; install the package `z3-solver`")
    return found


def query(theory: Theory, facts: Sequence[Term], claim: Term, extra: Sequence[Axiom]) -> str:
    """A script that is unsatisfiable exactly if the facts imply the claim."""
    assertions = [*facts, not_(claim)]
    assertions += [_mention(theory, t) for t in _hidden(theory, assertions)]
    axioms, _ = theory.relevant(assertions, extra)
    terms = [*(a.formula for a in axioms), *assertions]
    rename = _Names()
    return _PREAMBLE + _declarations(theory, terms, rename) \
        + "".join(f"(assert {smt(t, rename)})\n" for t in terms) + "(check-sat)\n(get-info :reason-unknown)\n"


def _mention(theory: Theory, term: Term) -> Term:
    """A fact that says nothing about a term. An equation with a new constant would do, but Z3 removes it."""
    name = f"mentioned.{term.sort}"
    if name not in theory.functions:
        theory.declare(name, (term.sort,), BOOL)
    return theory.call(name, term)


def _hidden(theory: Theory, assertions: Sequence[Term]) -> list[Term]:
    """The closed terms that occur only below quantifiers. Z3 does not match triggers against those."""
    found: dict[Term, None] = {}
    seen: set[Term] = set()

    def visit(term: Term, below: bool) -> None:
        if below and term.op in theory.functions and term.args and not variables(term):
            found.setdefault(term)
        elif term.args and term not in seen:
            if below:
                seen.add(term)
            for arg in term.args:
                visit(arg, below or bool(term.bound))

    for assertion in assertions:
        visit(assertion, False)
    return list(found)


class _Names:
    """Printed names. Constants are numbered by their first use, so that an edit elsewhere does not change a query."""

    def __init__(self) -> None:
        self.numbers: dict[str, str] = {}

    def __call__(self, name: str) -> str:
        if "!" in name:
            name = self.numbers.setdefault(name, f"{name.partition('!')[0]}!{len(self.numbers) + 1}")
        return symbol(name)


def _declarations(theory: Theory, terms: Sequence[Term], rename: Callable[[str], str]) -> str:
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

    for term in subterms(terms):
        use(term.sort)
        for variable in term.bound:
            use(variable.sort)
        if term.kind != "app":
            continue
        if term.op in theory.functions:
            functions[term.op] = theory.functions[term.op]
        elif not term.args and term not in (TRUE, FALSE) and value_of(term) is None and term.op not in constructors:
            constants[term.op] = term.sort
    for args, result in functions.values():
        for sort in (*args, result):
            use(sort)
    lines = [f"(declare-sort {symbol(s)} 0)" for s in sorted(sorts) if s in theory.elements or s in theory.maps]
    data = [s for s in sorted(sorts) if s in theory.datatypes]
    if data:
        shapes = " ".join("(" + " ".join(
            "(" + " ".join([symbol(c.name), *(f"({symbol(f)} {symbol(s)})" for f, s in c.fields)]) + ")"
            for c in theory.datatypes[sort]) + ")" for sort in data)
        lines.append(f"(declare-datatypes ({' '.join(f'({symbol(s)} 0)' for s in data)}) ({shapes}))")
    lines += [f"(declare-fun {rename(n)} ({' '.join(symbol(a) for a in args)}) {symbol(result)})"
              for n, (args, result) in sorted(functions.items())]
    lines += [f"(declare-const {rename(n)} {symbol(sort)})" for n, sort in constants.items()]
    return "\n".join(lines) + "\n"


class QueryError(Exception):
    """Z3 rejects the text of a query, which is a defect of this package."""


def solve(text: str) -> Answer:
    """Run Z3 on a script. A crash of the solver proves nothing."""
    try:
        done = subprocess.run([find_solver(), "-in", "-smt2"], input=text, capture_output=True, text=True, timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return "unknown"
    lines = done.stdout.splitlines()
    error = next((line for line in lines if line.startswith("(error")), None)
    if error is not None:
        if any(word in error for word in ("declar", "unknown constant", "unknown sort", "parse", "unexpected", "invalid", "mismatch")):
            raise QueryError(error)
        return "unknown"
    if done.returncode != 0 or not lines:
        return "unknown"
    if lines[0] == "unsat":
        return "proved"
    return "unproved" if lines[0] == "sat" or "incomplete" in done.stdout else "unknown"


def solve_all(texts: Sequence[str]) -> list[Answer]:
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(solve, texts))
