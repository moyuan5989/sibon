"""The methods of `str`. Some are defined by the operations on sequences; of the others, only a few properties are known."""
from __future__ import annotations

from collections.abc import Sequence

from sibon.tool.types.table import STR_METHODS
from sibon.tool.vc.terms import Term, and_, eq, implies, ite, not_, num, or_, var
from sibon.tool.vc.theory import TEXT, Theory

_STRIP = frozenset({"strip", "lstrip", "rstrip"})
_KIND = frozenset({"isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower"})


def within(theory: Theory, part: Term, text: Term) -> Term:
    return theory.on("within", part, text)


def text_method(theory: Theory, name: str, args: Sequence[Term]) -> Term:
    """The arguments must be allowed."""
    text, *rest = args
    if len(args) == 2 and name in ("startswith", "removeprefix"):
        size = theory.length(rest[0])
        begins = and_((size <= theory.length(text), theory.equal(theory.take(text, size), rest[0])))
        return begins if name == "startswith" else ite(begins, theory.drop(text, size), text)
    if name in ("endswith", "removesuffix"):
        where = theory.length(text) - theory.length(rest[0])
        ends = and_((num(0) <= where, theory.equal(theory.drop(text, where), rest[0])))
        return ends if name == "endswith" else ite(ends, theory.take(text, where), text)
    function = f"str.{name}({','.join(a.sort for a in args)})"
    if function not in theory.functions:
        theory.declare(function, [a.sort for a in args], theory.sort(STR_METHODS[name].result))
        _describe(theory, name, function, [var(f"p.{i}", a.sort) for i, a in enumerate(args)])
    return theory.call(function, *args)


def _describe(theory: Theory, name: str, function: str, params: Sequence[Term]) -> None:
    result = theory.call(function, *params)
    size, zero = theory.length, num(0)
    text, *rest = params

    def rule(label: str, body: Term, *patterns: Term | tuple[Term, ...]) -> None:
        theory.axiom(f"{name}_{label}.{len(params)}", params, body, *(patterns or (result,)))

    if name in ("find", "rfind"):
        part = rest[0]
        there = and_((zero <= result, result + size(part) <= size(text), eq(theory.take(theory.drop(text, result), size(part)), part)))
        rule("result", or_((eq(result, num(-1)), there)))
        if len(rest) == 1:
            rule("exists", eq(eq(result, num(-1)), not_(within(theory, part, text))), result, (within(theory, part, text), result))
        else:
            rule("start", or_((eq(result, num(-1)), rest[1] <= result)))
    elif name == "count":
        rule("natural", and_((zero <= result, eq(eq(result, zero), not_(within(theory, rest[0], text))))))
    elif name in _STRIP:
        rule("part", within(theory, result, text))
    elif name in _KIND:
        rule("empty", implies(eq(size(text), zero), not_(result)))
    elif name == "split":
        if rest:
            rule("some", or_((eq(size(rest[0]), zero), num(1) <= size(result))))
        if len(rest) == 1:
            missing = and_((not_(eq(size(rest[0]), zero)), not_(within(theory, rest[0], text))))
            rule("missing", implies(missing, eq(result, theory.append(theory.nil(result.sort), text))))
    elif name == "replace":
        rule("missing", or_((eq(size(rest[0]), zero), within(theory, rest[0], text), eq(result, text))))
    elif name == "join":
        parts, x = rest[0], var("x", TEXT)
        nothing, longer = theory.nil(parts.sort), theory.append(parts, x)
        theory.axiom("join_nothing", [text], eq(theory.call(function, text, nothing), theory.nil(TEXT)), theory.call(function, text, nothing))
        joined = ite(eq(size(parts), zero), x, theory.concat(theory.concat(result, text), x))
        theory.axiom("join_append", [text, parts, x], eq(theory.call(function, text, longer), joined), theory.call(function, text, longer))
