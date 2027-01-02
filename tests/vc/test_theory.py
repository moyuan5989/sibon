"""Every axiom holds for Python values, whatever the operations return outside their domain."""
import random
from itertools import combinations, product
from collections import Counter

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.types.check import check_types
from sibon.tool.vc.module import Context
from sibon.tool.vc.theory import Axiom
from sibon.tool.vc.verify import obligations
from logic import INTEGERS, Model

# One use of everything that declares axioms.
PROGRAM = '''\
# sibon: 2027
from __future__ import annotations
from bisect import bisect_left, bisect_right, insort
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from heapq import heapify, heappop, heappush

from sibon import SPEC, Mut, decreases, ensures, is_heap, old, requires


@dataclass(frozen=True, slots=True)
class Item:
    name: str
    size: int


def sequences(xs: tuple[int, ...], ys: Mut[list[int]], k: int) -> int:
    a = sorted(xs) == ys and min(xs, default=0) == max(xs, default=0)
    b = [0] * k == ys and xs * k == xs and tuple(reversed(xs)) == xs
    c = [x + k for x in xs]
    d = [x * 2 for x in xs if x > k]
    e = [i for i in range(k)] == ys
    if k in ys:
        ys.remove(k)
        c.append(ys.index(k) if k in ys else 0)
    f = [i + x for i, x in enumerate(xs)]
    g = [len(p) for p in ("a", "bc")]
    h = sum(1 for x in xs if x > k) + sum(-2 for _ in ys) + len([x for x in xs if x == k])
    return sum(c) + sum(d) + sum(f) + sum(g) + h if a and b or e else xs.count(k)


def matrix(rows: tuple[tuple[int, ...], ...], k: int) -> list[list[int]]:
    return [[x + k + len(rows) for x in row] for row in rows]


def records(items: tuple[Item, ...], names: tuple[str, ...]) -> list[str]:
    if names == tuple(sorted(names)) and "a" in names:
        return [i.name for i in items if i.size > 0 and i.name != ""]
    return [str(i.size) for i in items]


def text(s: str, n: int, o: int | None) -> str:
    if "b" < s and "ab" in s or s == "abc" or [c for c in s] == ["a"] or sum(1 for c in s if c != "a") == n:
        return s + str(n)
    return s[1:] if o is None else s[:o // n]


def methods(s: str, t: str, a: int, b: int) -> str:
    p = s.ljust(a) + s.rjust(a) + s.center(a) + s.zfill(a) + s.ljust(b, t) + s.rjust(b, t) + s.center(b, t)
    q = s.partition(t)[0] + s.rpartition(t)[2]
    n = s.find(t, a, b) + s.rfind(t, a) + s.rindex(t, a, b) + s.count(t, a) + s.count(t, a, b)
    m = len(s.rsplit(t)) + len(s.rsplit(t, a))
    if s.isascii() or s.isdecimal() or s.isnumeric() or s.isidentifier():
        return p
    return q[n:m]


def tables(d: Mapping[str, int], e: dict[int, bool], xs: tuple[int, ...], k: int) -> int:
    small = {a: v for a, v in d.items() if v < k}
    parity = {x % 3: x == k for x in xs}
    if dict(d) == small and e | parity == e and 1 in e:
        return sum(d.values())
    return len(e)


def columns(d: dict[str, int], e: dict[int, bool], k: int) -> int:
    a = sorted([(-v, name) for name, v in d.items()])
    b = [name for name, v in d.items() if v > k] + [name + "a" for name in d if name != "a"]
    c = [v + k for v in d.values()] + [v for v in d.values() if v != k] + [x for x, v in e.items() if v]
    return len(a) + len(b) + sum(sorted(c))


def sets(s: set[int], t: frozenset[int], names: set[str], xs: tuple[int, ...], k: int) -> int:
    u = s | {x + k for x in t if x > k}
    v = (s & u) - set(xs) ^ {k}
    v.discard(3)
    if v <= u and len(v) == len(xs) or sorted(names) == ["a"] or u.isdisjoint(xs):
        return sum(u) + len(sorted(s))
    return len(names)


def functions(f: Callable[[int], int], g: Callable[[Item], tuple[int, str]], items: list[Item], xs: list[int], k: int) -> int:
    a = sorted(items, key=g) == sorted(items, key=lambda i: i.size + k, reverse=True)
    b = sorted(items, key=lambda i: (i.name, f(i.size))) == items
    c = min(items, key=g).size + max(xs, key=f, default=k) + min(xs, key=lambda x: f(x) - k)
    return c if a or b else f(k)


def places(xs: Mut[list[int]], names: list[str], pairs: Mut[list[tuple[int, str]]], x: int, name: str) -> int:
    insort(xs, x)
    insort(pairs, (x, name))
    if sorted(xs + [x]) == xs or pairs == sorted(pairs) or sorted(pairs + [(x, name)]) == pairs:
        return bisect_left(names, name)
    return bisect_right(names, name) + bisect_left(pairs, (x, name)) + bisect_left(pairs, (x,)) - bisect_right(pairs, (x,))


def heaps(xs: Mut[list[int]], jobs: Mut[list[tuple[int, str]]], x: int, name: str) -> int:
    if SPEC:
        requires(is_heap(xs) and is_heap(jobs) and len(xs) > 0 and len(jobs) > 0)
        ensures(sum(xs) == sum(old(xs)) and sorted(xs) == sorted(old(xs)) and is_heap(xs) and sorted(jobs) == [] and is_heap(xs[:-1]))
    heappush(xs, x)
    heappush(jobs, (x, name))
    least = heappop(xs)
    job = heappop(jobs)
    heapify(xs)
    heapify(jobs)
    ready = [j for j in jobs if j[0] < x]
    return least + job[0] + len(sorted(ready)) + sum(sorted([y for y in xs if y != x]))


@dataclass(frozen=True, slots=True)
class Tree:
    names: frozenset[str]
    left: Tree | None
    others: tuple[Tree, ...]
    table: tuple[tuple[int, ...], ...]


def trees(t: Tree, todo: list[Tree], known: dict[str, Tree], groups: set[tuple[int, str]]) -> int:
    if SPEC:
        decreases(t, todo, known, groups)
    if len(todo) > 1 and "a" in known:
        rest = todo[:len(todo) - 1]
        rest.extend(t.others)
        return trees(t, rest + todo[1:], known, groups) + trees(todo[-1], [], known, groups)
    return 0 if t.left is None else trees(t.left, [t], known, groups) + sum(trees(o, [], known, groups) for o in t.others)


def unique(d: dict[int, str], s: frozenset[int], k: int) -> bool:
    return sorted(d) == sorted(s) and sorted([x for x in d if x > k]) == sorted({x for x in s if x > k})


def letters(s: str, t: list[str]) -> bool:
    return "".join(t) + "".join(reversed(t)) == s and "".join(list(s)) == s


def chosen_keys(d: dict[str, int], k: int) -> bool:
    return [n for n in sorted(d) if d[n] > k] == [n for n in d if d[n] > k and n != ""]


def looked_up(d: dict[int, int], e: dict[int, str], s: frozenset[int], xs: list[int], k: int, v: int, name: str) -> bool:
    if SPEC:
        requires(all(x in d for x in e) and all(x in d for x in xs) and k in e)
    seen = [(v, d[x]) for x, v in e.items() if x not in s]
    row = sorted(list(e), key=lambda x: d[x])
    fallen = sorted(xs, key=lambda x: d[x], reverse=True)
    chosen = {x: d[x] for x in row if x not in s}
    return len(seen) + len(row) + len(fallen) + len(chosen) + sum(d[x] for x in xs) > 0


def decorated(names: list[str], k: int) -> bool:
    return [n for _, n in sorted((len(n) * k, n) for n in names)] == sorted(names, key=lambda n: (len(n) * k, n))


def everyday(rows: tuple[tuple[int, ...], ...], s: str, words: list[str], a: int, b: int) -> int:
    if SPEC:
        requires(0 <= b < 9 and s != "")
    c = [x + a for row in rows for x in row if x > a]
    d = (a & b | a ^ 12) + (a << b) + (a >> b) + (a * 8 & b) + ~a
    e = s.find("a") + s.find("b", a) + s.rfind("a") + s.count("ab") + len(s.strip()) + len(s.split()) + len(s.split("a")) + len(s.split("a", a % 3))
    f = s.isdigit() or s.isalpha() or s.islower() or s.removesuffix("a") == s.replace("a", "b") or ", ".join(words) == s or s.endswith("b")
    return sum(c) + d + e if f else sum(x * y * z for x, y, z in zip(range(0, a, 2), range(0, a, 2), range(0, a, 2), strict=True))
'''

# Each search brings axioms about each comprehension, so these are on their own.
CHOICES = '''\
# sibon: 2027
from bisect import bisect_left, bisect_right


def chosen(xs: list[int], pairs: list[tuple[int, str]], d: dict[str, int], s: str, x: int, y: int) -> int:
    a = [v for v in xs if x < v <= y]
    b = [name for t, name in pairs if t < x] + [name for t, name in pairs if t != y]
    c = sorted([(-v, name) for name, v in d.items()])
    e = sorted([v + x for v in xs if v != y])
    rows = bisect_left(c, (x,)) + bisect_right(c, (x,)) + bisect_left(pairs, (y, s)) + bisect_right(pairs, (x,))
    f = [c for c in s if c != "a"] + [c for c in s if c < "b"]
    return len(a) + len(b) + rows + bisect_left(e, x) + bisect_right(xs, x) + len(f) + sum(v * 2 for v in xs)
'''

# What loops compute.
LOOPS = '''\
# sibon: 2027
from __future__ import annotations


def widest(xs: list[int], k: int) -> int:
    best, last = 0, 0
    for x in xs:
        if last < k and x - last > best:
            best = x - last
        last = x
    return best


def joined(rows: list[tuple[int, int]], low: int) -> list[tuple[int, int]]:
    found: list[tuple[int, int]] = []
    for start, end in rows:
        if start < low:
            continue
        if found and found[-1][1] == start:
            found[-1] = found[-1][0], end
        else:
            found.append((start, end))
    return found


def first(d: dict[int, int], rows: list[list[int]], k: int) -> int | None:
    total = k
    for row in rows:
        for x in row:
            if x in d:
                return d[x] + total
            if x == k:
                break
            total += x
        if total < 0:
            break
    return None


def counted(d: dict[int, int], s: str) -> dict[str, int]:
    found: dict[str, int] = {}
    for c in s:
        found[c] = found.get(c, 0) + 1
    for v in d.values():
        found = {c: n + v for c, n in found.items()}
    return found


def uses(d: dict[int, int], xs: list[int], rows: list[tuple[int, int]], s: str) -> int:
    return widest(xs, 2) + len(joined(rows, 1)) + (first(d, [xs], 3) or 0) + len(counted(d, s))
'''


def axioms(program: str) -> tuple[Context, list[Axiom]]:
    src = SourceFile("program.py", program)
    typed = check_types(src)
    assert not typed.diagnostics
    context = Context(src, typed)
    reports = obligations(context)
    assert not [r for r in reports if r.unsupported], [r.unsupported for r in reports]
    context.theory.number(context.theory.text("7"))
    return context, context.theory.axioms


CONTEXT, AXIOMS = axioms(PROGRAM)
CHOSEN, MORE = axioms(CHOICES)
SUMMED, STEPS = axioms(LOOPS)


def cases(context: Context, found: list[Axiom], most: int) -> list[tuple[Context, Axiom]]:
    """The first ones of each kind: a program with many comprehensions has the same rules for each of them."""
    kinds: Counter[str] = Counter()
    kept: list[tuple[Context, Axiom]] = []
    for axiom in found:
        kind = axiom.label.partition(" ")[0]
        kinds[kind] += 1
        if kinds[kind] <= most:
            kept.append((context, axiom))
    return kept


CASES = cases(CONTEXT, AXIOMS, 45) + cases(CHOSEN, MORE, 25) + [(SUMMED, a) for a in STEPS if " fold." in a.label]


def test_the_program_uses_every_kind_of_axiom() -> None:
    labels = {a.label.partition(".")[0].partition(" ")[0] for _, a in CASES}
    assert {"at_append", "sum_nonneg", "code_point", "literal", "digits_injective", "number_digits", "at_range", "at_zip<Seq<Int>,Seq<Int>>",
            "at_filled", "sum_filled", "count_filled", "sum_repeated", "order_sorted", "in_order", "bisect_left", "bisect_right", "insert_bisect_right", "slot_sorted", "slot_sorted_up", "own_slot_sorted_up", "heap_first", "heappush_count", "heappop_left", "heapify_heap", "heappop_sorted", "sorted", "permutation_sorted_up", "min", "max", "take", "origin", "kept", "division", "division_near", "division_sign", "count_take_step", "count_drop_step", "keys_set", "sum_same", "merged_set",
            "in_differ", "card_union", "repeated", "distinct", "listed_at", "total_add", "rising", "result", "order_sorted_up", "order_sorted_down", "element_min_by", "element_sorted_up", "bound_sorted_down", "element_max_by", "bound_min_by", "size_natural", "size_element", "size_last", "size_first", "size_drop",
            "size_made", "size_parts", "sum_first", "append_flat", "origin_flat", "item_flat", "bits_either_order", "bits_natural", "bits_negative",
            "bits_same", "power_positive", "find_exists", "find_start", "count_natural", "strip_part", "split_missing", "replace_missing",
            "find_end", "rfind_start", "rfind_end", "count_missing", "rsplit_some", "rsplit_missing", "split_count", "partition_whole", "rpartition_whole",
            "ljust_length", "rjust_length", "center_length", "zfill_length", "isascii_empty", "isdecimal_empty", "isnumeric_empty", "isidentifier_empty",
            "join_append", "join_characters", "join_character", "join_concat", "sorted_items", "sorted_column", "columns", "was_sorted_up", "stable_sorted_down", "distinct_sorted", "distinct_keys", "distinct_listed", "isdigit_empty", "none", "single", "places", "first_key", "again", "update", "sum_update", "there_first", "before_first", "append_first", "marks", "origin_update", "origin_values", "origin_image", "alike_chosen", "whole_chosen", "rest_chosen", "order_marked", "rest_marked", "order_total", "positive_total", "total", "before", "behind", "between", "number", "number_of", "parts_cut", "count_cut", "contains_cut", "sum_cut", "append_zip<Seq<Int>,Seq<Int>>", "through", "elsewhere", "beside", "moved", "gone_sorted_up", "last_sorted_up", "now_sorted_up", "alike_sorted_up", "update_twice", "same_cut", "keys", "has", "get"} <= labels


@pytest.mark.parametrize(("context", "axiom"), CASES, ids=[a.label for _, a in CASES])
def test_axiom(context: Context, axiom: Axiom) -> None:
    formula = axiom.formula
    body = formula.args[0] if formula.kind == "forall" else formula
    relevant = 0
    for seed in range(2000):
        model = Model(context, random.Random(seed))
        for _ in range(20 if formula.kind == "forall" else 1):
            env = {v: model.rng.choice(INTEGERS) if v.sort == "Int" else model.sample(v.sort) for v in formula.bound}
            assert model.run(body, env), f"{axiom.label}: {body} with {env}"
            relevant += body.op != "=>" or bool(model.run(body.args[0], env))
        if seed >= 40 and relevant >= 40:
            return
    # Few conditions choose two elements of a random list, but the order of their places is the same rule for all comprehensions.
    assert axiom.label.startswith("places ") and relevant, f"{axiom.label} was hardly tested: {relevant}"


def test_a_function_is_not_assumed_in_its_own_proof() -> None:
    """Also if it leads back to itself only through another function."""
    src = SourceFile("program.py", """\
# sibon: 2027
def even(n: int) -> bool:
    return n == 0 or odd(n - 1)


def odd(n: int) -> bool:
    return n != 0 and even(n - 1)


def outside(n: int) -> bool:
    return even(n)
""")
    context = Context(src, check_types(src))
    assert context.axioms_for("even", None) == []
    assert {a.label for a in context.axioms_for("outside", None)} >= {"definition even", "folding even", "definition odd", "folding odd"}


def test_loops_are_functions_of_what_they_use() -> None:
    """The variables that decide about each other come together, and each of the others has a function of its own."""
    sizes = sorted((len(f.state), len(f.captured)) for f in SUMMED.folds.made.values())
    assert sizes == [(1, 0), (1, 0), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 2), (2, 2), (3, 2), (3, 2)], sizes


@pytest.mark.parametrize("down", [False, True])
def test_the_items_of_a_sorted_list(down: bool) -> None:
    """Keys from which a random list comes are rare among random functions, so `sorted_items` is tested with the right ones too."""
    for length in range(5):
        for rows in product(product(range(3), range(3)), repeat=length):
            keys = {item: (rank, item) for rank, item in rows}
            if all(keys[item] == (rank, item) for rank, item in rows):
                assert [item for _, item in sorted(rows, reverse=down)] == sorted((item for _, item in rows), key=keys.__getitem__, reverse=down)


@pytest.mark.parametrize(("falling", "down"), [*product([False, True], repeat=2)])
def test_a_column_of_a_sorted_list(falling: bool, down: bool) -> None:
    """`sorted_column`, for all small lists of rows, all orders of their items and all keys."""
    agree = 0
    for length in range(4):
        for rows in product(product(range(2), range(3)), repeat=length):
            for others in product(range(3), repeat=length):
                for keys in product(range(2), repeat=3):
                    def before(a: tuple[int, int], b: tuple[int, int]) -> bool:
                        p, q = a[1], b[1]
                        ahead = keys[p] > keys[q] if down else keys[p] < keys[q]
                        return ahead or keys[p] == keys[q] and others.index(p) < others.index(q)

                    def above(a: tuple[int, int], b: tuple[int, int]) -> bool:
                        return a > b if falling else a < b

                    if all(item in others for _, item in rows) and all(
                            above(a, b) and before(a, b) or above(b, a) and before(b, a) for a, b in combinations(rows, 2)):
                        agree += 1
                        assert [item for _, item in sorted(rows, reverse=falling)] == sorted(others, key=keys.__getitem__, reverse=down)
    assert agree > 50
