"""Substitution below quantifiers."""
from sibon.tool.vc.terms import INT, eq, quantify, substitute, var, variables

x, y, k = var("x", INT), var("y", INT), var("k", INT)


def test_a_free_variable_is_not_captured() -> None:
    result = substitute(quantify("exists", [k], eq(x, k)), {x: k + y})
    assert set(variables(result)) == {k, y}
    (bound,) = result.bound
    assert bound != k and result.args[0] == eq(k + y, bound)


def test_nested_quantifiers_with_the_same_name() -> None:
    inner = quantify("forall", [k], eq(k, x))
    result = substitute(quantify("exists", [k], inner), {x: k})
    assert variables(result) == (k,)


def test_other_quantifiers_stay_as_they_are() -> None:
    term = quantify("exists", [k], eq(x, k))
    assert substitute(term, {x: y}) == quantify("exists", [k], eq(y, k))


def test_a_variable_that_is_bound_again_stays() -> None:
    inner = quantify("forall", [x], eq(x, k))
    assert substitute(inner, {x: y}) == inner
    assert substitute(inner, {x: y, k: y}) == quantify("forall", [x], eq(x, y))
