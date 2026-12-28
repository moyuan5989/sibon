"""Contracts about the calls of capabilities. The correct programs are in `conformance/proofs/calls.py`."""
from pathlib import Path

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

CORPUS = (Path(__file__).resolve().parents[2] / "conformance" / "proofs" / "calls.py").read_text()


def report(source: str) -> tuple[str, str]:
    """The verdict for `f`, and the first counterexample."""
    src = SourceFile("program.py", f"{CORPUS}\n\n{source}")
    assert not check(src)
    [found] = prove(src, {"f"})
    return found.verdict, next((o.example.what for o in found.open if o.example is not None), "")


# Each contract is false for some run.
REFUTED = {
    "a call too many": """\
def f(bank: Mut[Bank]) -> None:
    if SPEC:
        raises(Down)
        ensures(len(calls(bank.pay)) == 1)
    bank.pay("a", 1)
    bank.pay("b", 1)
""",
    "a call that failed is a call": """\
def f(bank: Mut[Bank]) -> None:
    if SPEC:
        ensures(len(calls(bank.pay)) == 0 or calls(bank.pay)[0].ok)
    try:
        bank.pay("a", 1)
    except Down:
        pass
""",
    "a call before an exception": """\
def f(bank: Mut[Bank]) -> None:
    if SPEC:
        raises(Down, then=len(calls(bank.pay)) == 0)
    bank.pay("a", 1)
""",
    "the arguments at the time of the call": """\
def f(bank: Mut[Bank]) -> int:
    if SPEC:
        raises(Down)
        ensures(lambda r: calls(bank.pay)[0].args == ("a", r))
    n = 1
    bank.pay("a", n)
    n += 1
    return n
""",
    "the order of the calls": """\
def f(bank: Mut[Bank]) -> None:
    if SPEC:
        raises(Down)
        ensures(calls(bank.pay)[0].args[0] == "b")
    bank.pay("a", 1)
    bank.pay("b", 1)
""",
    "the result": """\
def f(bank: Bank) -> int:
    if SPEC:
        ensures(lambda r: r == calls(bank.rate)[0].result)
    n = bank.rate()
    m = bank.rate()
    return m
""",
    "a call in another function": """\
def f(bank: Mut[Bank]) -> None:
    if SPEC:
        raises(Down)
        ensures(len(calls(bank.pay)) == 0)
    once(bank, "a")
""",
    "a loop": """\
def f(bank: Mut[Bank], orders: tuple[str, ...]) -> None:
    if SPEC:
        raises(Down)
        ensures(len(calls(bank.pay)) <= 2)
    for order in orders:
        bank.pay(order, 1)
""",
    "an invariant that the last round breaks": """\
def f(bank: Mut[Bank], n: int) -> None:
    if SPEC:
        raises(Down)
    for i in range(n):
        if SPEC:
            invariant(len(calls(bank.pay)) == 0)
        bank.pay("a", 1)
""",
    "a recursive call": """\
def f(bank: Mut[Bank], n: int) -> None:
    if SPEC:
        requires(n >= 0)
        raises(Down)
        ensures(len(calls(bank.pay)) == 1)
        decreases(n)
    bank.pay("a", 1)
    if n > 0:
        f(bank, n - 1)
""",
    "a call in finally": """\
def f(bank: Mut[Bank], log: Mut[Log]) -> None:
    if SPEC:
        raises(Down, then=len(calls(log.write)) == 0)
    try:
        bank.pay("a", 1)
    finally:
        log.write("a")
""",
    "one child after the other": """\
async def f(web: Web) -> None:
    if SPEC:
        raises(Down)
        ensures(len(calls(web.get)) == 1)
    await gather(fetched(web, "a"), fetched(web, "b"))
""",
}

# True in the run that the counterexample search looks at, in which children run one after the other, but not always. Or a callee
# does not promise it.
UNPROVED = {
    "the order between children": """\
async def f(web: Web) -> None:
    if SPEC:
        raises(Down)
        ensures(calls(web.get)[0].args == ("a",))
    await gather(fetched(web, "a"), fetched(web, "b"))
""",
    "the order between children of gather_all": """\
async def f(web: Web) -> None:
    if SPEC:
        raises(Down)
        ensures(implies(len(calls(web.get)) > 0, calls(web.get)[0].args == ("a",)))
    await gather_all((fetched(web, u) for u in ("a", "b")), limit=2)
""",
    "children that go on after a failure": """\
async def f(web: Web) -> bool:
    if SPEC:
        ensures(lambda r: r or calls(web.get)[-1].ok)
    try:
        await gather(fetched(web, "a"), fetched(web, "b"))
    except Down:
        return False
    return True
""",
    "a child that starts before another one fails": """\
async def f(web: Web, other: Web) -> int:
    if SPEC:
        ensures(lambda r: r == 0 or len(calls(other.get)) == 0)
    try:
        await gather(fetched(web, "a"), fetched(other, "b"))
    except Down:
        return 1
    return 0
""",
    "a callee without a promise": """\
def g(bank: Mut[Bank]) -> None:
    pass


def f(bank: Mut[Bank]) -> None:
    if SPEC:
        ensures(len(calls(bank.pay)) == 0)
    g(bank)
""",
    "one capability for two parameters": """\
def g(one: Bank, other: Bank) -> int:
    if SPEC:
        ensures(len(calls(one.rate)) == 1 and calls(one.rate)[0].result == 1 and len(calls(other.rate)) == 0)
    while True:
        if SPEC:
            invariant(len(calls(other.rate)) == 0 and len(calls(one.rate)) == 0)
            decreases(0)
        pass


def f(bank: Bank) -> int:
    if SPEC:
        ensures(len(calls(bank.rate)) == 1)
    return g(bank, bank)
""",
}


@pytest.mark.parametrize("name", REFUTED)
def test_false_contracts_are_refuted(name: str) -> None:
    verdict, example = report(REFUTED[name])
    assert verdict == "refuted" and example


@pytest.mark.parametrize("name", UNPROVED)
def test_what_does_not_follow_is_not_proved(name: str) -> None:
    assert report(UNPROVED[name])[0] in ("unproved", "refuted")


@pytest.mark.parametrize("clause, code", [
    ("requires(len(calls(bank.pay)) == 0)", "S424"), ("ensures(len(old(calls(bank.pay))) == 0)", "S424"), ("ensures(len(calls(bank)) == 0)", "S424"),
    ("ensures(len(calls(bank.save)) == 0)", "S401"), ("ensures(len(calls(once)) == 0)", "S424"),
])
def test_where_calls_belongs(clause: str, code: str) -> None:
    src = SourceFile("program.py", f"{CORPUS}\n\ndef f(bank: Mut[Bank]) -> None:\n    if SPEC:\n        {clause}\n    pass\n")
    assert [d.code for d in check(src)] == [code]


def test_calls_do_not_belong_in_executable_code() -> None:
    src = SourceFile("program.py", f"{CORPUS}\n\ndef f(bank: Mut[Bank]) -> int:\n    return len(calls(bank.pay))\n")
    assert [d.code for d in check(src)] == ["S123"]


@pytest.mark.parametrize("body", [
    "_ = (one if flag else other).rate()", "one = other\n    _ = one.rate()", "one, n = other, 1\n    _ = one.rate()",
    "x = one if flag else None\n    if x is not None:\n        _ = x.rate()", "match one:\n        case x:\n            _ = x.rate()",
    "asked(one if flag else other)",
])
def test_a_capability_keeps_its_name(body: str) -> None:
    """Otherwise a proof would not know which parameter a call goes to."""
    src = SourceFile("program.py", f"{CORPUS}\n\ndef asked(bank: Bank) -> None:\n    _ = bank.rate()\n\n\n"
                                   f"def f(one: Bank, other: Bank, flag: bool) -> None:\n    {body}\n")
    assert [d.code for d in check(src)] == ["S406"]


def test_a_shadowed_name_has_no_calls() -> None:
    src = SourceFile("program.py", f"{CORPUS}\n\ndef f(bank: Mut[Bank]) -> None:\n    if SPEC:\n"
                                   "        ensures(all(len(calls(bank.pay)) == 0 for bank in (1,)))\n    pass\n")
    assert "S424" in [d.code for d in check(src)]


def test_the_same_object_for_two_parameters_refutes_nothing() -> None:
    verdict, example = report("""\
def g(bank: Bank) -> int:
    return bank.rate()


def f(one: Bank, other: Bank, n: int) -> None:
    if SPEC:
        decreases(n)
    if n > 0:
        f(one, one, n - 1)
    else:
        _ = g(one)
        if SPEC:
            assert len(calls(one.rate)) == 1 and len(calls(other.rate)) == 0
""")
    assert verdict == "unproved" and not example
