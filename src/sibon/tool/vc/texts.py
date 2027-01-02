"""The methods of `str`. Some are defined by the operations on sequences; of the others, only a few properties are known."""
from __future__ import annotations

from collections.abc import Sequence

from sibon.tool.types.table import STR_METHODS
from sibon.tool.vc.terms import BOOL, INT, Term, and_, eq, implies, ite, not_, num, or_, quantify, var
from sibon.tool.vc.theory import DIGITS, TEXT, Theory

_STRIP = frozenset({"strip", "lstrip", "rstrip"})
_KIND = frozenset({"isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower", "isdecimal", "isnumeric", "isidentifier", "isascii"})


def within(theory: Theory, part: Term, text: Term) -> Term:
    return theory.on("within", part, text)


def text_method(theory: Theory, name: str, args: Sequence[Term]) -> Term:
    """The arguments must be allowed."""
    text, *rest = args
    if len(args) == 2 and name in ("startswith", "removeprefix"):
        size = theory.length(rest[0])
        begins = and_((size <= theory.length(text), theory.equal(theory.take(text, size), rest[0])))
        return begins if name == "startswith" else ite(begins, theory.drop(text, size), text)
    if len(args) == 2 and name in ("endswith", "removesuffix"):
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

    def fits(n: Term) -> Term:
        return and_((num(-(2**63)) <= n, n < num(2**63)))

    def rule(label: str, body: Term, *patterns: Term | tuple[Term, ...]) -> None:
        theory.axiom(f"{name}_{label}.{len(params)}", params, body, *(patterns or (result,)))

    if name in ("find", "rfind"):
        part = rest[0]
        there = and_((zero <= result, result + size(part) <= size(text), eq(theory.take(theory.drop(text, result), size(part)), part)))
        rule("result", or_((eq(result, num(-1)), there)))
        if len(rest) == 1:
            rule("exists", eq(eq(result, num(-1)), not_(within(theory, part, text))), result, (within(theory, part, text), result))
        else:
            start = ite(rest[1] < zero, size(text) + rest[1], rest[1])
            rule("start", or_((eq(result, num(-1)), start <= result)))
            if len(rest) == 3:
                end = ite(rest[2] < zero, size(text) + rest[2], rest[2])
                rule("end", or_((eq(result, num(-1)), result + size(part) <= ite(end < zero, zero, end))))
    elif name == "count":
        rule("natural", zero <= result)
        if len(rest) == 1:
            rule("missing", eq(eq(result, zero), not_(within(theory, rest[0], text))))
    elif name in ("ljust", "rjust", "center", "zfill"):
        width = rest[0]
        valid = [fits(width)]
        if len(rest) == 2:
            valid.append(eq(size(rest[1]), num(1)))
        length = ite(size(text) < width, width, size(text))
        rule("length", implies(and_(valid), eq(size(result), length)))
    elif name in ("partition", "rpartition"):
        left, sep, right = (theory.part(result, i) for i in range(3))
        whole = theory.concat(theory.concat(left, sep), right)
        rule("whole", implies(zero < size(rest[0]), eq(whole, text)))
    elif name in _STRIP:
        rule("part", within(theory, result, text))
    elif name in _KIND:
        rule("empty", implies(eq(size(text), zero), result if name == "isascii" else not_(result)))
        if name in ("isdecimal", "isdigit"):                       # `int("²")` fails, although `"²".isdigit()`
            works, value = theory.number(text)
            digits = result if name == "isdecimal" else and_((result, text_method(theory, "isascii", [text])))
            rule("number", implies(and_((digits, size(text) <= num(DIGITS))), and_((works, zero <= value))), (result, works), (result, value))
    elif name in ("split", "rsplit"):
        if rest:
            allowed = and_((zero < size(rest[0]), *(fits(n) for n in rest[1:])))
            rule("some", implies(allowed, num(1) <= size(result)))
        if len(rest) == 1:
            missing = and_((not_(eq(size(rest[0]), zero)), not_(within(theory, rest[0], text))))
            rule("missing", implies(missing, eq(result, theory.append(theory.nil(result.sort), text))))
            rule("count", implies(zero < size(rest[0]), eq(size(result), text_method(theory, "count", [text, rest[0]]) + num(1))))
    elif name == "replace":
        rule("missing", or_((eq(size(rest[0]), zero), within(theory, rest[0], text), eq(result, text))))
    elif name == "join":
        parts, x = rest[0], var("x", TEXT)
        nothing, longer = theory.nil(parts.sort), theory.append(parts, x)
        theory.axiom("join_nothing", [text], eq(theory.call(function, text, nothing), theory.nil(TEXT)), theory.call(function, text, nothing))
        joined = ite(eq(size(parts), zero), x, theory.concat(theory.concat(result, text), x))
        theory.axiom("join_append", [text, parts, x], eq(theory.call(function, text, longer), joined), theory.call(function, text, longer))
        _without_separator(theory, function, parts.sort)


def _without_separator(theory: Theory, function: str, sort: str) -> None:
    """`"".join(parts)`, above all for a list of single characters, which has the same places as the text."""
    parts, more, i, zero = var("s", sort), var("t", sort), var("i", INT), num(0)
    size, part = theory.length, theory.at(parts, i)

    def whole(s: Term) -> Term:
        return theory.call(function, theory.nil(TEXT), s)

    theory.declare(f"characters.{sort}", (sort,), BOOL)
    characters, inside = theory.call(f"characters.{sort}", parts), and_((zero <= i, i < size(parts)))
    other = quantify("exists", [i], and_((inside, not_(eq(size(part), num(1))))), [(part,)])
    text = whole(parts)
    theory.axiom("join_characters", [parts], or_((and_((characters, eq(size(text), size(parts)))), other)), text)
    theory.axiom("join_character", [parts, i], implies(and_((characters, inside)), eq(theory.at(text, i), theory.at(part, zero))), theory.at(text, i))
    theory.axiom("join_concat", [parts, more], eq(whole(theory.concat(parts, more)), theory.concat(text, whole(more))), whole(theory.concat(parts, more)))
