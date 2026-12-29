"""Facts that one round of a loop finds out, but that do not hold for all of them or not until the end."""
from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove

WRONG = """\
# sibon: 2027
from __future__ import annotations
from sibon import SPEC, Mut, ensures, requires, invariant, decreases


def moving(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: not r or all(x >= 5 for x in xs))
    low = 5
    for x in xs:
        if x < low:
            return False
        low = 0
    return True


def redefined(xs: list[int], low: int) -> bool:
    if SPEC:
        ensures(lambda r: not r or all(x >= low for x in xs))
    for x in xs:
        if x < low:
            return False
        low -= 1
    return True


def swallowed(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: all(x != 0 for x in xs))
    n = 0
    for x in xs:
        try:
            n = 10 // x
        except ZeroDivisionError:
            continue
    return n


def after_finally(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: all(x > 0 for x in xs))
    for x in xs:
        try:
            if x <= 0:
                raise ValueError()
        except ValueError:
            n = 1
        finally:
            m = 2
    return True


def twice(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: all(x > 0 for x in xs))
    i = 0
    while i < 2:
        if SPEC:
            decreases(2 - i)
        for x in xs:
            if x <= 0:
                break
        i += 1
    return True


def changed(xs: Mut[list[int]]) -> bool:
    if SPEC:
        ensures(lambda r: not r or all(x > 0 for x in xs))
    for i in range(len(xs)):
        if xs[i] <= 0:
            return False
        xs[i] = -1
    return True


def last_only(xs: list[int]) -> int:
    if SPEC:
        requires(len(xs) > 0)
        ensures(lambda r: all(x == r for x in xs))
    y = 0
    for x in xs:
        y = x
    return y


def nested_break(rows: list[list[int]]) -> bool:
    if SPEC:
        ensures(lambda r: all(x > 0 for row in rows for x in row))
    for row in rows:
        for x in row:
            if x <= 0:
                break
    return True


def paired(a: list[int], b: list[int]) -> bool:
    if SPEC:
        requires(len(a) == len(b) + 1)
        ensures(lambda r: not r or all(x > 0 for x in a))
    for x, y in zip(a[1:], b, strict=True):
        if x <= 0:
            return False
    return True


def numbered(a: list[int]) -> int:
    if SPEC:
        ensures(lambda r: all(a[j] != 0 for j in range(r + 1) if j < len(a)))
    for i, x in enumerate(a, start=1):
        if x == 0:
            return i
    return len(a)


def members(s: set[int], d: dict[int, int]) -> bool:
    if SPEC:
        ensures(lambda r: not r or all(d[k] > 0 for k in d))
    for k in d:
        if d[k] < 0:
            return False
    return True


def always_leaves(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    for x in xs:
        if x > 0:
            return 1
        elif x < 0:
            return 2
        else:
            continue
    return 0


def no_end(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: len(xs) == 0)
    for x in xs:
        break
    return 0


def shadow(xs: list[int]) -> bool:
    if SPEC:
        ensures(lambda r: r == any(all(x <= y for y in xs) and x > 3 for x in xs))
    for x in xs:
        if all(x <= y for y in xs):
            return x > 3
    return True
"""


def test_a_fact_of_one_round_is_not_one_of_all_rounds() -> None:
    src = SourceFile("rounds.py", WRONG)
    assert not check(src)
    assert {r.function for r in prove(src) if r.function != "<module>" and r.verdict != "refuted"} == set()


SAME_NAMES = """\
# sibon: 2027
from __future__ import annotations
from sibon import SPEC, ensures, requires


def old_way(xs: list[int]) -> bool:
    if SPEC:
        requires(len(xs) == 2)
        ensures(lambda r: not r)
    b = any(j == 1 for j in range(2))
    return all(b and xs[i + 1] == 0 for i in range(1))


def in_a_round(xs: list[int]) -> bool:
    if SPEC:
        requires(len(xs) == 2 and xs[1] == 0)
        ensures(lambda r: r)
    b = any(j == 1 for j in range(2))
    for k in range(1):
        if not all(b and i in {0} and xs[i + 1] == xs[k + 1] for i in range(1)):
            return True
    return False


def earlier(xs: list[int]) -> bool:
    if SPEC:
        requires(len(xs) == 2 and xs[1] == 0)
        ensures(lambda r: r)
    b = any(j == 1 for j in range(2))
    for k in range(2):
        if k == 1:
            return False
        if not all(b and i in {0} and xs[i + 1] == xs[k + 1] for i in range(1)):
            return True
    return True
"""


def test_quantifiers_with_the_same_variable_are_kept_apart() -> None:
    src = SourceFile("names.py", SAME_NAMES)
    assert not check(src)
    assert {r.function: r.verdict for r in prove(src) if r.function != "<module>"} == dict.fromkeys(("old_way", "in_a_round", "earlier"), "refuted")
