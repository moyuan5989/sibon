"""What a call promises if nothing uses its result."""
import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

HEADER = '''\
# sibon: 2027
from sibon import SPEC, ensures, raises, requires


def positive(n: int) -> None:
    if SPEC:
        raises(ValueError, n <= 0)
        ensures(n * n >= n)
    if n <= 0:
        raise ValueError


def total(n: int) -> int:
    return 0 if n <= 0 else n + total(n - 1)


def gauss(n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(2 * total(n) == n * (n + 1))
    if n > 0:
        gauss(n - 1)


def counted(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(2 * total(n) == n * (n + 1))
        ensures(lambda r: r == n)
    gauss(n)
    return n


'''

PROVED = {
    "a result that is None": """\
def f(n: int) -> None:
    if SPEC:
        requires(n >= 7)
    gauss(n)
    assert 2 * total(n) == n * (n + 1)
""",
    "a result that is discarded": """\
def f(n: int) -> None:
    if SPEC:
        requires(n >= 7)
    counted(n)
    assert 2 * total(n) == n * (n + 1)
""",
    "a hypothesis of an induction": """\
def f(n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(2 * total(n) == n * (n + 1))
    if n > 0:
        f(n - 1)
""",
}

OPEN = {
    "no hypothesis for the same argument": """\
def f(n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(total(n) == n)
    f(n)
""",
    "no promise after an exception": """\
def f(n: int) -> None:
    try:
        positive(n)
    except ValueError:
        pass
    assert n > 0
""",
}


def verdict(source: str) -> str:
    src = SourceFile("program.py", HEADER + source)
    assert not check(src)
    [found] = prove(src, {"f"})
    return found.verdict


@pytest.mark.parametrize("name", PROVED)
def test_the_contract_is_known(name: str) -> None:
    assert verdict(PROVED[name]) == "proved"


@pytest.mark.parametrize("name", OPEN)
def test_nothing_else_is_known(name: str) -> None:
    assert verdict(OPEN[name]) in ("unproved", "refuted")
