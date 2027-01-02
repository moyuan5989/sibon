"""The text of queries, which has to be what a plain walk through the terms gives."""
from __future__ import annotations

from collections.abc import Iterable
from itertools import product
from pathlib import Path

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import deep_recursion
from sibon.tool.types.check import check_types
from sibon.tool.vc.module import Context
from sibon.tool.vc.solver import LONGER, MULTIPLES, RESOURCES, patient, query
from sibon.tool.vc.terms import BOOL, INT, Printer, Term, app, eq, not_, quantify, smt, subterms, symbol, value_of, var
from sibon.tool.vc.theory import Axiom, Theory
from sibon.tool.vc.verify import obligations

PROOFS = Path(__file__).resolve().parents[2] / "conformance" / "proofs"
x = var("x", INT)


def plain(t: Term) -> str:
    if t.bound:
        bound = " ".join(f"({symbol(v.op)} {symbol(v.sort)})" for v in t.bound)
        patterns = " ".join(f":pattern ({' '.join(map(plain, p))})" for p in t.patterns)
        return f"({t.kind} ({bound}) {f'(! {plain(t.args[0])} {patterns})' if patterns else plain(t.args[0])})"
    if t.args:
        return f"({symbol(t.op)} {' '.join(map(plain, t.args))})"
    value = value_of(t)
    return symbol(t.op) if value is None else str(value) if value >= 0 else f"(- {-value})"


def chosen(theory: Theory, terms: Iterable[Term], extra: Iterable[Axiom], unfold: bool, late: bool) -> list[Axiom]:
    known: dict[str, int] = {}
    waiting = [a for a in (*theory.axioms, *extra) if (unfold or not a.unfolds) and (late or not a.late)]
    found: list[Axiom] = []
    while True:
        for t in subterms(terms):
            if t.kind == "app":
                known.setdefault(t.op, len(known))
        ready = {i: min(sorted((known[n] for n in needs), reverse=True) for needs in a.needs if needs <= known.keys())
                 for i, a in enumerate(waiting) if any(needs <= known.keys() for needs in a.needs)}
        if not ready:
            return found
        batch = [waiting[i] for i in sorted(ready, key=lambda i: (ready[i], i))]
        waiting = [a for i, a in enumerate(waiting) if i not in ready]
        found += batch
        terms = [a.formula for a in batch]


@pytest.mark.parametrize("name", ["stores", "columns", "constructors", "sequences"])
def test_axioms_and_text(name: str) -> None:
    src = SourceFile(f"{name}.py", (PROOFS / f"{name}.py").read_text())
    with deep_recursion():
        context = Context(src, check_types(src))
        goals = [(g, item.axioms) for item in obligations(context) for g in item.goals]
        assert len(goals) > 5
        for goal, axioms in goals[::7]:
            terms = [*goal.facts, not_(goal.claim)]
            for unfold, late in ((True, False), (False, True), (True, True)):
                assert context.theory.relevant(terms, axioms, unfold=unfold, late=late)[0] == chosen(context.theory, terms, axioms, unfold, late)
            assert [smt(t) for t in terms] == [plain(t) for t in terms]


def test_equal_terms_with_other_patterns() -> None:
    calls = [app(f, (x,), INT) for f in "fg"]
    first, second = (Term("forall", (eq(calls[0], calls[1]),), BOOL, "forall", (x,), ((call,),)) for call in calls)
    printer = Printer()
    assert first == second and [printer.text(first), printer.text(second)] == [plain(first), plain(second)]


def test_a_query_does_not_depend_on_the_numbers_of_names() -> None:
    src = SourceFile("columns.py", (PROOFS / "columns.py").read_text())
    theory = Context(src, check_types(src)).theory

    def about(*numbers: int) -> str:
        a, b = (app(f"n!{i}", (), INT) for i in numbers)
        return query(theory, [a <= b, b <= a + 1], eq(a, b), ())
    assert about(3, 7) == about(40, 2) != about(3, 3)


def test_products_as_names() -> None:
    """What a query without multiplication knows about `m * n` holds for it."""
    q, d = var("q", INT), var("d", INT)
    for rule in MULTIPLES:
        divided, value = rule.args[0].args[1].args
        for a, b in product(range(-4, 5), repeat=2):
            if b:
                assert rule.bound == (q, d) and (a * b // b if divided.op == "floordiv" else a * b % b) == (a if value == q else 0)


def test_the_last_attempt_has_more_resources() -> None:
    src = SourceFile("empty.py", "# sibon: 2027\n")
    first = query(Context(src, check_types(src)).theory, [], eq(x, x), [])
    assert first.count(f"(set-option :rlimit {RESOURCES})") == 1
    assert patient(first) == first.replace(str(RESOURCES), str(LONGER * RESOURCES))


def test_a_hidden_field_says_nothing_new() -> None:
    """One constant for each `[i]` in `forall i: weight(Box([i])) == i` would say that one box has every weight."""
    src = SourceFile("program.py", """\
# sibon: 2027
class Box:
    def __init__(self, items: list[int]) -> None:
        self.items = items


def same(box: Box) -> bool:
    return box.items == [1]
""")
    context = Context(src, check_types(src))
    obligations(context)
    theory = context.theory
    i, items = var("i", INT), theory.sequence_of(INT)

    def box(part: Term) -> Term:
        return theory.new("class.Box", [part])

    every = quantify("forall", [i], eq(app("weight", (box(theory.append(theory.nil(items), i)),), INT), i))
    theory.declare("weight", ("class.Box",), INT)
    one = eq(app("box!1", (), "class.Box"), box(app("items!2", (), items)))
    left, _ = theory.only_fields([every, one], [], frozenset())
    assert left[0] == every and left[1] != one
