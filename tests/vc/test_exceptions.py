"""Builtin exceptions and their subclasses."""
import pytest
from fuzz_values import accept

from sibon.tool.bir.model import Interpreter, Raised
from sibon.tool.replay.program import Program
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = """# sibon: 2027
from sibon import SPEC, ensures, raises


"""


@pytest.mark.parametrize(("error", "base"), [
    ("TypeError", "TypeError"), ("LookupError", "LookupError"), ("KeyError", "LookupError"), ("IndexError", "LookupError"),
    ("ZeroDivisionError", "ZeroDivisionError"), ("NotImplementedError", "NotImplementedError"),
])
def test_exceptions(error: str, base: str) -> None:
    text = HEADER + f"""def fail(n: int) -> int:
    if SPEC:
        raises({base}, n < 0)
    if n < 0:
        raise {error}("negative")
    return n


def f(n: int) -> int:
    if SPEC:
        ensures(lambda r: r == -1 if n < 0 else True)
    try:
        return fail(n)
    except {base}:
        return -1
"""
    src = SourceFile("errors.py", text)
    program = accept(text)
    assert program is not None
    assert not check(SourceFile("errors.py", text.replace('"negative"', "(n, 'negative')")))
    assert check(SourceFile("errors.py", text.replace('"negative"', "[n]")))
    assert all(r.verdict == "proved" for r in prove(src))
    assert Program(src, "fail").run([-1]) == []
    model = Interpreter(program.module, program.bodies)
    raised, _ = model.run("fail", [-1])
    assert isinstance(raised, Raised) and raised.error.name == error
    assert model.run("f", [-1])[0] == Program(src, "f").watching.call([-1]) == -1
    wrong = SourceFile("errors.py", text.replace(f"raises({base}, n < 0)", f"raises({base}, n > 0)"))
    assert next(r for r in prove(wrong) if r.function == "fail").verdict == "refuted"


@pytest.mark.parametrize("error", ["RuntimeError", "NotImplementedError"])
def test_runtime_error_is_declared_and_not_caught(error: str) -> None:
    src = SourceFile("errors.py", HEADER + f"def f(n: int) -> int:\n    if SPEC:\n        raises(RuntimeError, n < 0)\n"
                                           f"    if n < 0:\n        raise {error}\n    return n\n")
    assert not check(src)
    assert prove(src)[-1].verdict == "proved" and Program(src, "f").run([-1]) == []


def test_a_base_class_without_a_handler_is_one_goal() -> None:
    src = SourceFile("errors.py", HEADER + "def fail() -> None:\n    if SPEC:\n        raises(LookupError)\n    raise KeyError\n\n\n"
                                           "def f(n: int) -> None:\n    try:\n        fail()\n    except KeyError:\n        pass\n")
    assert not check(src)
    assert [o.goal.kind for o in prove(src)[-1].open] == ["no LookupError"]


def test_subclass_handler_is_reachable_through_a_base_contract() -> None:
    src = SourceFile("errors.py", HEADER + """def fail(xs: list[int]) -> int:
    if SPEC:
        raises(LookupError)
    return xs[0]


def f(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r != -1)
    try:
        return fail(xs)
    except IndexError:
        return -1
    except LookupError:
        return 0
""")
    assert not check(src)
    assert prove(src)[-1].verdict == "refuted"
