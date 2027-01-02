"""What `--fn` says about a goal without a proof."""
from sibon.tool.cli import proof_text
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.vc.verify import Fact, Open, Report

HEADER = '''\
# sibon: 2027
from sibon import SPEC, ensures, invariant, mutating, old, raises, requires


def total(n: int) -> int:
    return 0 if n <= 0 else n + total(n - 1)


'''


def explained(source: str, name: str) -> Report:
    src = SourceFile("program.py", HEADER + source)
    assert not check(src)
    [found] = prove(src, {name}, explained=True)
    return found


def facts(goal: Open) -> dict[str, Fact]:
    assert goal.view is not None
    return {f.text: f for f in goal.view.facts}


def test_the_open_parts_of_a_conjunction() -> None:
    report = explained("""\
def f(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r > n and (total(total(r)) >= n and r == n + 1))
    return n + 1
""", "f")
    [goal] = report.open
    assert goal.view is not None and (goal.view.left, goal.view.parts) == (("total(total(r)) >= n",), 3)
    assert "    open: total(total(r)) >= n\n    the other 2 of 3 parts are proved\n" in proof_text(report)


CALLS = """\
def grows(n: int, k: int) -> None:
    if SPEC:
        requires(0 <= k <= n)
        ensures(total(k) <= total(n))
        ensures(all(total(i) >= 0 for i in range(k)))
    if k < n:
        grows(n - 1, k)


def f(n: int, i: int) -> None:
    if SPEC:
        requires(n >= 9)
    grows(n + 1, 3)
    if n > 20:
        grows(n, k=4)
    grows(n, i % 7)
    assert total(total(n)) >= n
"""


def test_the_facts_are_in_terms_of_the_caller() -> None:
    [goal] = explained(CALLS, "f").open
    known = facts(goal)
    assert {"n >= 9", "total(3) <= total(n + 1)", "total(4) <= total(n)"} <= known.keys()
    assert (known["n >= 9"].kind, known["n >= 9"].sometimes) == ("requires", False)
    assert (known["total(4) <= total(n)"].kind, known["total(4) <= total(n)"].sometimes) == ("call", True)
    assert "all((total(i) >= 0 for i in range(3)))" in known                 # and not with another `i` inside
    assert "all(total(i) >= 0 for i in range(k))" in known


def test_what_an_open_goal_is_used_for() -> None:
    report = explained("""\
def f(n: int) -> None:
    if SPEC:
        requires(n >= 0)
    assert total(total(n)) >= n
    assert total(total(n)) + 1 > n
    assert n + 1 > 0
""", "f")
    assert [o.name for o in report.open] == ["assertion#1"] and report.conditional == ("assertion#2",)
    assert "the proofs of assertion#2 use goals that are open" in proof_text(report)


def test_a_goal_that_relies_on_another() -> None:
    first, second = explained("""\
def f(n: int) -> None:
    if SPEC:
        requires(n >= 0)
    assert total(total(n)) >= n
    assert total(total(total(n))) >= n
""", "f").open
    assert [f.open for f in facts(second).values() if f.open] == ["assertion#1"] and not any(f.open for f in facts(first).values())


def test_a_loop_that_breaks_an_invariant() -> None:
    report = explained("""\
class Shelf:
    def __init__(self) -> None:
        self.books: list[int] = []
        self.pages = 0

    @invariant
    def counted(self) -> bool:
        return self.pages == sum(self.books)

    @mutating
    def count(self) -> None:
        self.pages = 0
        for pages in self.books:
            self.pages += pages
""", "Shelf.count")
    [goal] = report.open
    assert goal.goal.text == "Shelf.counted" and goal.view is not None and len(goal.view.loops) == 1
    assert f"the loop in line {goal.view.loops[0]} is not proved to keep it in every round" in proof_text(report)


def test_nothing_is_explained_unless_somebody_asks() -> None:
    src = SourceFile("program.py", HEADER + CALLS)
    assert all(o.view is None for r in prove(src) for o in r.open)
