"""Text operations and sequence copies in the two semantics."""
import pytest
from fuzz_values import accept, to_value

from sibon.tool.bir.model import Interpreter
from sibon.tool.replay.program import Program
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove
from sibon.tool.types.check import check_types
from sibon.tool.vc.verify import verify

HEADER = """# sibon: 2027
from sibon import SPEC, ensures, raises, requires


"""
CASES = [
    *(("str", f"s.{m}()", f"s.{m}(0)") for m in ("capitalize", "title", "swapcase", "casefold")),
    *(("bool", f"s.{m}()", f"s.{m}(0)") for m in ("isascii", "isdecimal", "isnumeric", "isidentifier")),
    *(("str", f"s.{m}(9, 'ß')", f"s.{m}(9, 1)") for m in ("ljust", "rjust", "center")),
    ("str", "s.zfill(7)", "s.zfill(s)"),
    ("list[str]", "s.splitlines()", "s.splitlines(True)"),
    ("list[str]", "s.rsplit('²', 1)", "s.rsplit('²', 'a')"),
    *(("tuple[str, str, str]", f"s.{m}('²')", f"s.{m}(0)") for m in ("partition", "rpartition")),
    *(("int", f"s.{m}('²', -5, 9)", f"s.{m}('²', -5, s)") for m in ("find", "rfind", "count")),
    *(("bool", f"s.{m}('', 20, 30)", f"s.{m}('', s)") for m in ("startswith", "endswith")),
    *(("str", f"f'{{n:{spec}}}'", "f'{n:.2}'") for spec in ("d", ",", "_", "x", "X", "o", "b", "+08d", "*>6", "0^8_x")),
    ("str", "f'{s:·<7.4}'", "f'{s:+5}'"),
    ("str", "s[::-1]", "s[1::-1]"),
    ("list[int]", "xs[::-1]", "xs[::1]"),
    ("int", "sum((n,) * 3)", "sum((s,) * 3)"),
    ("int", "sum([n] * 3)", "sum([s] * 3)"),
]


@pytest.mark.parametrize(("ty", "expr", "bad"), CASES)
def test_values(ty: str, expr: str, bad: str) -> None:
    text = HEADER + f"""def f(s: str, n: int, xs: list[int]) -> {ty}:
    if SPEC:
        requires(-100000 <= n <= 100000)
        ensures(lambda r: r == {expr})
    return {expr}
"""
    src = SourceFile("text.py", text)
    program = accept(text)
    assert program is not None
    assert check(SourceFile("text.py", text.replace(expr, bad)))
    assert verify(src, check_types(src))[-1].verdict == "proved"
    wrong = SourceFile("text.py", text.replace("r == ", "r != "))
    assert verify(wrong, check_types(wrong))[-1].verdict == "unproved"
    model = Interpreter(program.module, program.bodies)
    for s in ("", "ßİe\u0301²", "²a²\r\nb", "-12"):
        args = [s, -12345, [1, 2]]
        expected = Program(src, "f").watching.call(args)
        result, _ = model.run("f", [to_value(a, program.module) for a in args])
        assert result == to_value(expected, program.module)


@pytest.mark.parametrize("method", ["index", "rindex"])
def test_bounded_index(method: str) -> None:
    text = HEADER + f"""def f(s: str) -> int:
    if SPEC:
        ensures(lambda r: r == -1 or 1 <= r < 5)
    try:
        return s.{method}("a", 1, 5)
    except ValueError:
        return -1
"""
    src = SourceFile("text.py", text)
    program = accept(text)
    assert program is not None
    assert check(SourceFile("text.py", text.replace("1, 5", "1, s")))
    assert prove(src)[-1].verdict == "proved"
    assert prove(SourceFile("text.py", text.replace("r == -1 or ", "")))[-1].verdict == "refuted"
    for s in ("", "aaa", "aaaaaa"):
        result, _ = Interpreter(program.module, program.bodies).run("f", [s])
        assert result == Program(src, "f").watching.call([s])


@pytest.mark.parametrize("field", ["n:{n}", "n!r", "n=", "n=:04d", "n:08.2f", "s:d", "s:,", "s:X", "n:,x", "n:#x", "n:99999999999999999999"])
def test_invalid_format(field: str) -> None:
    text = HEADER + f"def f(n: int, s: str) -> str:\n    return f'{{{field}}}'\n"
    assert any(d.code == "S122" and "width" in d.message for d in check(SourceFile("text.py", text)))


@pytest.mark.parametrize("spec", ["d", "+08", ",", "_d", "x", "X", "b", "o"])
def test_digit_limit(spec: str) -> None:
    text = HEADER + f"def f(n: int) -> str:\n    return f'{{n:{spec}}}'\n"
    src = SourceFile("text.py", text)
    assert not check(src)
    report = verify(src, check_types(src))[-1]
    assert [g.goal.kind for g in report.open] == ([] if spec in ("x", "X", "b", "o") else ["no ValueError"])


@pytest.mark.parametrize("method", ["center", "rjust", "ljust"])
def test_fill_is_an_obligation(method: str) -> None:
    text = HEADER + f"def f(s: str) -> str:\n    return s.{method}(0, 'e\\u0301')\n"
    src = SourceFile("text.py", text)
    assert not check(src)
    report = prove(src)[-1]
    assert report.verdict == "refuted" and report.open[0].goal.kind == "one character"


def test_reverse_is_a_copy() -> None:
    text = HEADER + "def f(xs: list[list[int]]) -> list[list[int]]:\n    return xs[::-1]\n"
    assert [d.code for d in check(SourceFile("text.py", text))] == ["S425"]


@pytest.mark.parametrize("claim", [
    'len("ß".casefold()) == 1', 'len("İ".swapcase()) == 1', '"²".isdecimal()', 'not "²".isnumeric()',
    '"e\\u0301".isascii()', '"²".isidentifier()', '"abc".endswith("c", 0, 1)', '"abc".startswith("", 4)',
    '"abc".count("a", 2) > 0', '"ß".rfind("", -2, -2) < 0', 'f"{15:x}" == f"{15:d}"',
])
def test_false_text_facts(claim: str) -> None:
    src = SourceFile("text.py", HEADER + f"def f() -> None:\n    assert {claim}\n")
    assert not check(src)
    assert prove(src)[-1].verdict == "refuted"


@pytest.mark.parametrize("method", ["partition", "rpartition", "rsplit"])
def test_empty_separator(method: str) -> None:
    text = HEADER + f"""def f(s: str, sep: str) -> int:
    if SPEC:
        raises(ValueError, sep == "")
    return len(s.{method}(sep))
"""
    src = SourceFile("text.py", text)
    assert not check(src)
    assert prove(src)[-1].verdict == "proved"


@pytest.mark.parametrize(("test", "verdict"), [
    ("s.isdecimal() and len(s) <= 4300", "proved"), ("s.isascii() and s.isdigit() and len(s) < 9", "proved"),
    ("s.isdigit() and len(s) < 9", "refuted"), ("s.isnumeric() and len(s) < 9", "refuted"), ("s.isdecimal()", "unproved"),
])
def test_int_after_a_test(test: str, verdict: str) -> None:
    text = HEADER + f"def f(s: str) -> int:\n    if SPEC:\n        ensures(lambda r: r >= -1)\n    return int(s) if {test} else -1\n"
    src = SourceFile("text.py", text)
    assert not check(src)
    assert prove(src)[-1].verdict == verdict
