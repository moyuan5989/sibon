"""The search for clauses that are missing in a proof."""
from __future__ import annotations

import ast
import json
from pathlib import Path

import pytest

from sibon.tool.cli import main
from sibon.tool.guess import projected, tidy
from sibon.tool.source import SourceFile
from sibon.tool.stages import advise, check, prove
from sibon.tool.suggest import Advice

HEADER = """\
# sibon: 2027
from sibon import SPEC, Mut, ensures, old, requires


"""


def advice(text: str, function: str = "f") -> Advice | None:
    src = SourceFile("program.py", HEADER + text)
    assert check(src) == []
    return advise(src, prove(src, [function], short=True)).get(function)


def added(text: str, given: Advice) -> str:
    """The function `f` with the clauses, all of which belong to its only loop."""
    lines = (HEADER + text).splitlines()
    at = given.clauses[0].line
    indent = " " * (len(lines[at]) - len(lines[at].lstrip()))
    return "\n".join([*lines[:at], f"{indent}if SPEC:", *(f"{indent}    {c.clause}" for c in given.clauses), *lines[at:]]) + "\n"


LOOPS = {
    "a sum": ("""\
def f(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(xs))
    t = 0
    for x in xs:
        t += x
    return t
""", {"invariant(t == sum(done(xs)))"}),
    "a filter": ("""\
def f(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == [x * 2 for x in xs if x > 0])
    out: list[int] = []
    for x in xs:
        if x <= 0:
            continue
        y = x * 2
        out.append(y)
    return out
""", None),
    "a search": ("""\
def f(xs: list[int], wanted: int) -> int | None:
    if SPEC:
        ensures(lambda r: r is None or 0 <= r < len(xs) and xs[r] == wanted)
        ensures(lambda r: r is not None or wanted not in xs)
    i = 0
    while i < len(xs):
        if xs[i] == wanted:
            return i
        i += 1
    return None
""", {"decreases(len(xs) - i)", "invariant(wanted not in xs[:i])"}),
    "a binary search": ("""\
def f(xs: list[int], wanted: int) -> int:
    if SPEC:
        requires(all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs))))
        ensures(lambda r: 0 <= r <= len(xs) and all(x < wanted for x in xs[:r]) and all(x >= wanted for x in xs[r:]))
    lo, hi = 0, len(xs)
    while lo < hi:
        mid = (lo + hi) // 2
        if xs[mid] < wanted:
            lo = mid + 1
        else:
            hi = mid
    return lo
""", None),
    "a balance": ("""\
def f(xs: Mut[list[int]]) -> int:
    if SPEC:
        ensures(lambda r: r == len(old(xs)) and len(xs) == 0)
    n = 0
    while len(xs) > 0:
        xs.pop()
        n += 1
    return n
""", None),
}


@pytest.mark.parametrize("name", LOOPS)
def test_with_the_clauses_the_function_is_proved(name: str) -> None:
    text, expected = LOOPS[name]
    given = advice(text)
    assert given is not None and not given.left and all(c.in_loop for c in given.clauses)
    assert expected is None or {c.clause for c in given.clauses} == expected
    whole = added(text, given).replace("import SPEC,", "import SPEC, decreases, done, invariant,")
    src = SourceFile("program.py", whole)
    assert check(src) == [] and prove(src)[1].verdict == "proved"


def test_a_contract_that_says_too_little() -> None:
    given = advice("""\
def clipped(n: int, top: int) -> int:
    if n > top + 100:
        return clipped(n - 100, top)
    return top if n > top else n


def f(n: int) -> int:
    if SPEC:
        ensures(lambda r: r <= 100)
    return clipped(n, 100)
""")
    assert given is not None and not given.left
    (clause,) = given.clauses
    assert (clause.function, clause.line, clause.in_loop) == ("clipped", 5, False)


def test_a_part_of_what_is_missing() -> None:
    """The clauses are true, and it is known that a goal stays open."""
    given = advice("""\
def f(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
        ensures(lambda r: r != 1000003)
    t = 0
    for x in xs:
        t += x if x > 0 else 0
    return t
""")
    assert given is not None and [c.clause for c in given.clauses] == ["invariant(t >= 0)"] and len(given.left) == 1


def test_no_advice_for_what_is_false() -> None:
    assert advice("def f(n: int) -> int:\n    if SPEC:\n        ensures(lambda r: r > n)\n    return n\n") is None


def test_a_loop_on_one_line_is_left_alone() -> None:
    assert advice("def f(xs: list[int]) -> int:\n    if SPEC:\n        ensures(lambda r: r == sum(xs))\n    t = 0\n    for x in xs: t += x\n    return t\n") is None


def test_no_advice_from_a_function_that_cannot_be_verified() -> None:
    """The guess `s.boxes == old(s.boxes)` compares dicts, for which the verifier has no equality."""
    text = """\
@dataclass(slots=True)
class Shelf:
    boxes: list[dict[str, int]]
    seen: int = 0


def f(s: Mut[Shelf], n: int) -> int:
    if SPEC:
        ensures(lambda r: r == 7)
    k = 7
    for i in range(n):
        if i == 70000:
            k = 8
        s.seen = i
    return k
"""
    given = advice("from dataclasses import dataclass\n" + text)
    assert given is None or not given.clauses


def test_a_measure_that_does_not_get_smaller_is_not_advice() -> None:
    given = advice("""\
def f(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: 0 <= r <= len(xs))
    n = 0
    i = 0
    while i < len(xs):
        if xs[i] == 70000:
            continue
        if xs[i] > 0:
            n += 1
        i += 1
    return n
""")
    assert given is None or not [c.clause for c in given.clauses if c.clause.startswith("decreases")]


COUNTERS = {
    "a counter": ("""\
def f(xs: list[int]) -> int:
    i = 0
    n = 0
    while i < len(xs):
        if xs[i] > 0:
            n += 1
        i += 1
    return n
""", ((8, "decreases(len(xs) - i)"),)),
    "two ends": ("""\
def f(xs: list[int]) -> bool:
    lo, hi = 0, len(xs) - 1
    while lo < hi:
        if xs[lo] != xs[hi]:
            return False
        lo += 1
        hi -= 1
    return True
""", ((7, "decreases(hi - lo)"), (7, "invariant(hi <= len(xs) - 1)"), (7, "invariant(lo >= 0)"))),
    "a quotient": ("""\
def f(n: int) -> int:
    k = 0
    while n >= 10:
        n //= 10
        k += 1
    return k
""", ((7, "decreases(n - 10 + 1)"),)),
}


@pytest.mark.parametrize("step", ["d.setdefault(len(w), []).append(w)", "if len(w) not in d:\n            d[len(w)] = []\n        d[len(w)].append(w)"])
@pytest.mark.parametrize("claim", ["all(len(w) in r for w in words)", "r == {len(w): [v for v in words if len(v) == len(w)] for w in words}"])
def test_grouping_needs_no_clauses(step: str, claim: str) -> None:
    text = f"""\
def f(words: list[str]) -> dict[int, list[str]]:
    if SPEC:
        ensures(lambda r: {claim})
        ensures(lambda r: all(len(w) == k for k in r for w in r[k]))
    d: dict[int, list[str]] = {{}}
    for w in words:
        {step}
    return d
"""
    (report,) = prove(SourceFile("program.py", HEADER + text), ["f"])
    assert report.verdict == "proved" and report.inferred


@pytest.mark.parametrize("name", COUNTERS)
def test_simple_loops_need_no_clauses(name: str) -> None:
    text, clauses = COUNTERS[name]
    src = SourceFile("program.py", HEADER + text)
    (report,) = prove(src, ["f"])
    assert (report.verdict, report.open, report.inferred) == ("proved", (), clauses)


@pytest.mark.parametrize("change", [
    ("i < len(xs)", "i <= len(xs)"), ("i = 0", "i = -1"), ("i += 1", "i += 0"), ("n += 1", "continue"), ("xs[i]", "xs[i + 1]"),
])
def test_nothing_is_inferred_for_a_wrong_loop(change: tuple[str, str]) -> None:
    text = HEADER + COUNTERS["a counter"][0]
    (report,) = prove(SourceFile("program.py", text.replace(*change, 1)), ["f"])
    assert report.verdict != "proved" and not report.inferred


ELEMENTS = {
    "a new list": """\
def f(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs) and all(r[i] == xs[len(xs) - i - 1] for i in range(len(xs))))
    r = [0] * len(xs)
    i = 0
    while i < len(xs):
        r[i] = xs[len(xs) - i - 1]
        i += 1
    return r
""",
    "in place": """\
def f(xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures(len(xs) == len(old(xs)) and all(xs[k] == abs(old(xs)[k]) for k in range(len(xs))))
    for i in range(len(xs)):
        if xs[i] < 0:
            xs[i] = -xs[i]
""",
    "from the end": """\
def f(xs: list[int]) -> int:
    if SPEC:
        requires(len(xs) > 0)
        ensures(lambda r: all(x <= r for x in xs))
    i = len(xs) - 1
    r = xs[i]
    while i >= 0:
        if xs[i] > r:
            r = xs[i]
        i = i - 1
    return r
""",
    "a text": """\
def f(a: str, b: str) -> str:
    if SPEC:
        ensures(lambda r: a.startswith(r) and b.startswith(r))
    r = ""
    for i in range(min(len(a), len(b))):
        if a[i] != b[i]:
            return r
        r += a[i]
    return r
""",
    "two loops": """\
def f(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: r == any(i != j and xs[i] + xs[j] == 0 for i in range(len(xs)) for j in range(len(xs))))
    n = len(xs)
    i = 0
    while i < n:
        j = 0
        while j < n:
            if i != j and xs[i] + xs[j] == 0:
                return True
            j = j + 1
        i = i + 1
    return False
""",
    "two numbers that go down": """\
def f(a: int, b: int) -> int:
    if SPEC:
        requires(a >= 1 and b >= 1)
        ensures(lambda r: r >= 1)
    x, y = a, b
    while x != y:
        if x > y:
            x -= y
        else:
            y -= x
    return x
""",
    "no element twice": """\
def f(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: r == all(xs[i] != xs[j] for i in range(len(xs)) for j in range(i + 1, len(xs))))
    seen: set[int] = set()
    i = 0
    while i < len(xs):
        if xs[i] in seen:
            return False
        seen.add(xs[i])
        i += 1
    return True
""",
}


@pytest.mark.parametrize("name", ELEMENTS)
def test_loops_over_the_elements_need_no_clauses(name: str) -> None:
    (report,) = prove(SourceFile("program.py", HEADER + ELEMENTS[name]), ["f"])
    assert report.verdict == "proved" and report.inferred


JOURNAL = """\
STATES: tuple[str, ...] = ("new", "paid", "shipped")


def f(events: list[tuple[str, str]]) -> tuple[list[str], str]:
    if SPEC:
        raises(ValueError)
        ensures(lambda r: len(r[0]) == len({e[0] for e in events}))
        ensures(lambda r: all(s in STATES for s in r[0]))
    state = "new"
    seen: dict[str, str] = {}
    log: list[str] = []
    for e in events:
        if e[0] in seen:
            if seen[e[0]] == e[1]:
                continue
            raise ValueError("used twice")
        if state == "new" and e[1] == "pay":
            state = "paid"
        elif state == "paid" and e[1] == "ship":
            state = "shipped"
        else:
            raise ValueError("not now")
        seen[e[0]] = e[1]
        log.append(state)
    return (log, state)
"""


def test_the_keys_that_a_loop_collects() -> None:
    src = SourceFile("program.py", HEADER.replace("requires", "raises, requires") + JOURNAL)
    assert [r.verdict for r in prove(src, ["f"])] == ["proved"]


def test_a_clause_about_one_part_of_the_result() -> None:
    assert ast.unparse(projected(ast.parse("all(p(x) for x in (log, state)[0])", mode="eval").body)) == "all((p(x) for x in log))"


def test_only_the_goal_that_lacks_a_clause_stays_open() -> None:
    (report,) = prove(SourceFile("program.py", HEADER + """\
def f(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r != 1000003)
    n = 0
    i = 0
    while i < len(xs):
        n += xs[i]
        i += 1
    return n
"""), ["f"])
    assert report.verdict == "unproved" and [(o.name, o.goal.text) for o in report.open] == [("postcondition#1", "r != 1000003")]
    assert "decreases(len(xs) - i)" in [clause for _, clause in report.inferred]


FREE = """\
# sibon: 2027
from __future__ import annotations
from dataclasses import dataclass
from sibon import SPEC, ensures


@dataclass(frozen=True)
class Meeting:
    room: str
    start: int
    end: int

    def overlaps(self, other: Meeting) -> bool:
        return self.room == other.room and self.start < other.end and other.start < self.end


def free(meetings: list[Meeting], new: Meeting) -> bool:
    if SPEC:
        ensures(lambda r: r == all(not m.overlaps(new) for m in meetings))
    for m in meetings:
        if m.overlaps(new):
            return False
    return True


def by_room(meetings: list[Meeting]) -> dict[str, list[Meeting]]:
    if SPEC:
        ensures(lambda r: all(m.room in r and m in r[m.room] for m in meetings))
    rooms: dict[str, list[Meeting]] = {}
    for m in meetings:
        if m.room not in rooms:
            rooms[m.room] = []
        rooms[m.room].append(m)
    return rooms
"""


def test_loops_that_a_contract_describes_need_no_clauses() -> None:
    found = {r.function: r for r in prove(SourceFile("rooms.py", FREE))}
    assert {n: (r.verdict, bool(r.inferred)) for n, r in found.items() if n in ("free", "by_room")} \
        == {"free": ("proved", False), "by_room": ("proved", True)}


@pytest.mark.parametrize("change", [("return False", "continue"), ("return True", "return len(meetings) < 2"), ("[m.room].append(m)", "[m.room] = [m]")])
def test_a_wrong_loop_with_a_contract_is_refuted(change: tuple[str, str]) -> None:
    found = {r.verdict for r in prove(SourceFile("rooms.py", FREE.replace(*change)))}
    assert "refuted" in found


def test_a_precondition_is_never_inferred() -> None:
    """`f` is right for every list that is not empty."""
    (report,) = prove(SourceFile("program.py", HEADER + """\
def f(xs: list[int]) -> int:
    best = xs[0]
    i = 1
    while i < len(xs):
        best = max(best, xs[i])
        i += 1
    return best
"""), ["f"])
    assert report.verdict == "refuted" and not report.inferred


def test_a_function_that_calls_one_with_inferred_clauses(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "counts.py"
    file.write_text(HEADER + COUNTERS["a counter"][0] + "\n\ndef g(xs: list[int]) -> int:\n    return f(xs) + 1\n")
    assert [(r.function, r.relies_on) for r in prove(SourceFile(str(file), file.read_text()), ["f", "g"])] == [("f", ()), ("g", ())]
    assert main(["check", str(file)]) == 0
    assert "2 only free of errors (1 with clauses that the checker found; `--suggest` shows them)" in capsys.readouterr().err
    assert main(["check", "--json", str(file)]) == 0
    records = {r["function"]: r["inferred"] for r in map(json.loads, capsys.readouterr().out.splitlines()[:-1])}
    assert records == {"counts.f": [{"line": 8, "clause": "decreases(len(xs) - i)"}], "counts.g": []}
    assert main(["check", "--suggest", str(file)]) == 0
    assert capsys.readouterr().out == f"""{file}:8:1: add to this loop: decreases(len(xs) - i)
    the checker proves this, and with it f
"""


def test_the_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "total.py"
    file.write_text(HEADER + LOOPS["a sum"][0])
    assert main(["check", "--suggest", str(file)]) == 0
    assert f"{file}:9:1: add to this loop: invariant(t == sum(done(xs)))\n    the checker proves this, and with it f\n" in capsys.readouterr().out
    assert main(["check", "--suggest", "--json", str(file)]) == 0
    (record,) = [r for r in map(json.loads, capsys.readouterr().out.splitlines()) if r["schema"] == "sibon.suggestion/1"]
    assert (record["for"], record["line"], record["clause"], record["open_after"]) == ("total.f", 9, "invariant(t == sum(done(xs)))", 0)
    assert main(["check", "--fast", "--suggest", str(file)]) == 2


def test_tidy() -> None:
    assert tidy("f(all((x > 0 for x in xs)), 'é', any((y for y in ys)))") == "f(all(x > 0 for x in xs), 'é', any(y for y in ys))"


COUNT_DOWN = """\
def down(n: int) -> int:
    while n > 0:
        n -= 1
    return n
"""


@pytest.mark.parametrize("before,after,line", [
    ("from sibon import (SPEC,  # proof\n)\n", "", 5),
    ("", "\nfrom typing import Literal\n", 3),
    ("from typing import Literal\n", "", 4),
])
def test_imports_around_a_loop(before: str, after: str, line: int) -> None:
    [report] = [r for r in prove(SourceFile("m.py", f"# sibon: 2027\n{before}{COUNT_DOWN}{after}")) if r.function == "down"]
    assert report.verdict == "proved" and report.inferred == ((line, "decreases(n)"),)


def test_long_expressions_are_not_repeated() -> None:
    rounds = "".join(f"        {x} = {' + '.join([y] * 12)}\n" for x, y in zip("abcdefgh", "nabcdefg", strict=True))
    text = COUNT_DOWN.replace("        n -=", rounds + "        n -=")
    [report] = [r for r in prove(SourceFile("m.py", f"# sibon: 2027\n{text}")) if r.function == "down"]
    assert report.verdict == "proved"
