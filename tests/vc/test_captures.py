"""A comprehension is a function of its source and of the values that it uses from outside."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.vc.terms import INT, Term, app, captures, num, var

SEQ = "Seq<Int>"


def head(xs: Term, n: Term) -> Term:
    return app("take", (xs, n), SEQ)


def test_a_list_with_a_computed_length_is_one_value() -> None:
    x, n, xs = var("x", INT), var("n", INT), var("xs", SEQ)
    inside = app("contains", (head(xs, n + 1), x), "Bool")
    assert captures([inside], [x]) == (head(xs, n + 1),)


def test_numbers_are_taken_apart() -> None:
    x, n, xs = var("x", INT), var("n", INT), var("xs", SEQ)
    assert captures([app("at", (xs, n + 1), INT) + x], [x]) == (xs, n)
    assert captures([x < n + 1], [x]) == (n,)


def test_what_depends_on_the_element_is_taken_apart() -> None:
    x, n, xs = var("x", INT), var("n", INT), var("xs", SEQ)
    assert captures([app("contains", (head(xs, x + n), num(1)), "Bool")], [x]) == (xs, n)


@pytest.mark.parametrize("same", ["xs[:max(0, n - 1)]", "xs[1:][:n]", "xs[:n] + [n + 1]"])
def test_a_list_and_what_it_equals_filter_alike(same: str) -> None:
    src = SourceFile("program.py", f"""\
# sibon: 2027
from sibon import SPEC, ensures, lemma, requires


@lemma
def f(xs: list[int], ys: list[int], d: dict[int, str], n: int) -> None:
    if SPEC:
        requires(n >= 0 and ys == {same})
        ensures([x for x in xs if x not in ys] == [x for x in xs if x not in {same}])
        ensures({{k: "" if k in ys else v for k, v in d.items()}} == {{k: "" if k in {same} else v for k, v in d.items()}})
""")
    assert not check(src)
    [report] = prove(src, {"f"})
    assert report.verdict == "proved"
