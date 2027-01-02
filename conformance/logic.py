"""The meaning of the verifier's terms on Python values.

Sequences are tuples, text is a tuple of code points, a dictionary is a tuple of pairs, a set is a frozenset, and a member of a datatype is
a tuple that starts with the name of its constructor. Outside the domain of an operation the result is arbitrary: it depends on the seed, so a
formula that says something about such a case is found out.
"""
from __future__ import annotations

import operator
import random
from bisect import bisect_left, bisect_right
from collections.abc import Callable, Mapping, Sequence
from heapq import heapify, heappop, heappush
from typing import Any, cast

from sibon.tool.replay.values import heap_ordered
from sibon.tool.vc.module import Context
from sibon.tool.vc.sizes import varies
from sibon.tool.vc.terms import BOOL, INT, Term, value_of
from sibon.tool.vc.theory import CODE_POINTS, DIGIT_LIMIT, TEXT

type Value = int | tuple[Value, ...] | frozenset[Value] | str              # a string is the name of a constructor
type Function = Callable[..., Value]

INTEGERS = range(-2, 6)                     # enough for quantifiers over positions in the short sequences below
_INTERPRETED: dict[str, Function] = {
    "+": operator.add, "-": operator.sub, "*": operator.mul, "=": operator.eq, "<": operator.lt, "<=": operator.le,
    "not": operator.not_,
}


class Model:
    def __init__(self, context: Context, rng: random.Random, functions: Mapping[str, Function] | None = None) -> None:
        self.context = context
        self.theory = context.theory
        self.rng = rng
        self.junk = rng.randrange(1 << 30)
        self.functions = dict(functions or {})
        self.texts = {t.op: tuple(map(ord, s)) for s, t in self.theory.texts.items()}
        self.pools: dict[str, list[Value]] = {}

    # --- values -------------------------------------------------------------------------------------------

    def value(self, sort: str, rng: random.Random, depth: int = 3) -> Value:
        if sort == INT:
            return rng.randrange(-3, 5)
        if sort == BOOL:
            return rng.random() < 0.5
        if sort == TEXT:
            return tuple(rng.choice((0, 48, 49, 57, 97, 98, 0xDF, 0x130, 0x301, 0xB2, 0x10FFFF)) for _ in range(rng.randrange(4)))
        if sort in self.theory.elements:
            return tuple(self.value(self.theory.elements[sort], rng, depth - 1) for _ in range(rng.randrange(4) if depth > 0 else 0))
        if sort in self.theory.arrows:
            return ("table", rng.randrange(1 << 30))
        if sort in self.theory.maps:
            key, value = self.theory.maps[sort]
            return tuple({self.value(key, rng, depth - 1): self.value(value, rng, depth - 1) for _ in range(rng.randrange(4))}.items())
        if sort in self.theory.sets:
            return frozenset(self.value(self.theory.sets[sort], rng, depth - 1) for _ in range(rng.randrange(4)))
        cases = self.theory.datatypes[sort]
        case = min(cases, key=lambda c: varies(self.theory, c.fields[0][1]) if c.fields else False) if depth <= 0 else rng.choice(cases)
        return (case.name, *(self.value(s, rng, depth - 1) for _, s in case.fields))

    def sample(self, sort: str) -> Value:
        """Often a value that was used before, also inside a sequence, so that equalities hold now and then."""
        pool = self.pools.setdefault(sort, [])
        tables = [s for s, parts in self.theory.maps.items() if sort in parts and self.pools.get(s)]
        if tables and self.rng.random() < 0.4:
            chosen = self.rng.choice(tables)
            entries = [e for table in self.pools[chosen][-6:] if isinstance(table, tuple) for e in table if isinstance(e, tuple)]
            if entries:
                return self.rng.choice(entries)[self.theory.maps[chosen].index(sort)]
        if sort in self.theory.maps and pool and self.rng.random() < 0.3:          # the same entries in another order
            table = self.rng.choice(pool[-6:])
            assert isinstance(table, tuple)
            pool.append(tuple(self.rng.sample(table, len(table))))
        holders = [s for s, e in (*self.theory.elements.items(), *self.theory.sets.items()) if e == sort and self.pools.get(s)]
        if holders and self.rng.random() < 0.4:
            sequence = self.rng.choice(self.pools[self.rng.choice(holders)][-6:])
            if isinstance(sequence, (tuple, frozenset)) and sequence:
                return self.rng.choice(sorted(sequence, key=repr))
        if len(pool) < 6 or self.rng.random() < 0.2:
            pool.append(self.value(sort, self.rng))
        return self.rng.choice(pool[-6:])

    def arbitrary(self, sort: str, *key: object) -> Value:
        return self.value(sort, random.Random(repr((self.junk, key))))

    # --- terms ---------------------------------------------------------------------------------------------

    def run(self, term: Term, env: Mapping[Term, Value]) -> Value:
        if term.kind in ("forall", "exists"):
            results = (self.run(term.args[0], {**env, **dict(zip(term.bound, values, strict=True))})
                       for values in self._assignments(term.bound, env))
            return all(results) if term.kind == "forall" else any(results)
        if term in env:
            return env[term]
        number = value_of(term)
        if number is not None:
            return number
        match term.op:
            case "true" | "false":
                return term.op == "true"
            case "and":
                return all(self.run(a, env) for a in term.args)
            case "or":
                return any(self.run(a, env) for a in term.args)
            case "=>":
                return not self.run(term.args[0], env) or self.run(term.args[1], env)
            case "ite":
                return self.run(term.args[1 if self.run(term.args[0], env) else 2], env)
            case _:
                return self.call(term, [self.run(a, env) for a in term.args])

    def _assignments(self, bound: Sequence[Term], env: Mapping[Term, Value]) -> list[tuple[Value, ...]]:
        """For a key or a member: every one in `env`, and another. No axiom can tell further ones apart."""
        found: list[tuple[Value, ...]] = [()]
        for variable in bound:
            tables = [v for t, v in env.items() if t.sort in self.theory.maps and self.theory.maps[t.sort][0] == variable.sort]
            keys = {e[0]: None for table in tables if isinstance(table, tuple) for e in table if isinstance(e, tuple)}
            sets = [v for t, v in env.items() if t.sort in self.theory.sets and self.theory.sets[t.sort] == variable.sort]
            keys |= {e: None for members in sets if isinstance(members, frozenset) for e in members}
            tables += sets
            if not tables and variable.sort != INT:
                raise NotImplementedError(f"a quantifier over {variable.sort}")
            some = (*keys, self.value(variable.sort, self.rng)) if tables else ()
            values = tuple(dict.fromkeys((*some, *INTEGERS))) if variable.sort == INT else some     # a number can be a key or a position
            found = [(*f, v) for f in found for v in values]
        return found

    def call(self, term: Term, args: list[Value]) -> Value:
        op, sort = term.op, term.sort
        if op in _INTERPRETED:
            return _INTERPRETED[op](*args)
        if op in ("div", "mod"):                # Euclidean: the remainder is never negative
            a, b = args
            assert isinstance(a, int) and isinstance(b, int)
            if b == 0:
                return self.arbitrary(INT, op, a)
            remainder = a % abs(b)
            return remainder if op == "mod" else (a - remainder) // b
        if op in self.texts:
            return self.texts[op]
        if op in self.functions:
            return self.functions[op](*args)
        if op.startswith("in_order."):          # `s == sorted(s)`
            return self.call(Term(op.removeprefix("in_order."), term.args, term.args[-1].sort), args) == args[-1]
        if op in self.context.arrows.made:
            return (op, *args)
        if op.partition(".")[2] in self.theory.arrows:
            return self._function(op.partition(".")[0], op, sort, args)
        if op in self.context.images:
            return self._image(op, args)
        if op in self.context.folds.made:
            return self._fold(op, args)
        if op.startswith("unset."):
            return self.arbitrary(sort, op)
        if op.startswith("from."):              # the place of an element that a condition chooses
            *given, i = args
            places = [place for place, chosen in enumerate(self._rounds(op.removeprefix("from."), given)) if chosen is not None]
            return places[i] if isinstance(i, int) and 0 <= i < len(places) else 0
        if op.startswith(("was.sorted", "now.sorted")):     # where an element of a sorted list was, and where one of the list is then
            function, items, i = args
            assert isinstance(items, tuple)
            kind, _, arrow = op[4:].partition(".")
            keys = [self._function("apply", f"apply.{arrow}", self.theory.arrows[arrow][1], [function, x]) for x in items]
            places = sorted(range(len(items)), key=lambda n: cast(Any, keys[n]), reverse=kind == "sorted_down")
            if not isinstance(i, int) or not 0 <= i < len(places):
                return 0
            return places[i] if op.startswith("was.") else places.index(i)
        if op.startswith("only."):              # the first place that a condition chooses
            return next((i for i, chosen in enumerate(self._rounds(op.removeprefix("only."), args)) if chosen is not None), 0)
        for cases in self.theory.datatypes.values():
            for case in cases:
                if op == case.name:
                    return (op, *args)
                if op == f"(_ is |{case.name}|)":
                    assert isinstance(args[0], tuple)
                    return args[0][0] == case.name
                for i, (selector, _) in enumerate(case.fields):
                    if op == selector:
                        assert isinstance(args[0], tuple)
                        return args[0][i + 1] if args[0][0] == case.name else self.arbitrary(sort, op, *args)
        return self._builtin(op.partition("<")[0] if op.startswith("zip<") else op.partition(".")[0], op, sort, args)

    def _function(self, name: str, op: str, sort: str, args: list[Value]) -> Value:
        function, *rest = args
        assert isinstance(function, tuple)
        if name == "apply":
            made = self.context.arrows.made.get(str(function[0]))
            if made is None:
                return self.arbitrary(sort, op, *args)
            return self.run(made.result, dict(zip((*made.captured, *made.params), (*function[1:], *rest), strict=True)))
        [items] = rest
        assert isinstance(items, tuple)
        arrow = op.partition(".")[2]

        def rank(x: Value) -> Any:
            return self._function("apply", f"apply.{arrow}", self.theory.arrows[arrow][1], [function, x])

        if name.startswith("sorted"):
            return tuple(sorted(items, key=rank, reverse=name == "sorted_down"))
        if not items:
            return self.arbitrary(sort, op, *args)
        return min(items, key=rank) if name == "min_by" else max(items, key=rank)

    def _rounds(self, op: str, args: list[Value]) -> list[dict[Term, Value] | None]:
        """The variables of a comprehension in each round, or None if its condition is false."""
        image = self.context.images[op]
        source, *captured = args
        assert isinstance(source, tuple)
        env = dict(zip(image.captured, captured, strict=True))
        return [e if self.run(image.condition, e) else None for e in ({**env, image.x: x} for x in source)]

    def _image(self, op: str, args: list[Value]) -> Value:
        image = self.context.images[op]
        built = [tuple(self.run(p, e) for p in image.parts) for e in self._rounds(op, args) if e is not None]
        return tuple(parts[0] for parts in built) if len(image.parts) == 1 else tuple({k: v for k, v in built}.items())

    def _fold(self, op: str, args: list[Value]) -> Value:
        fold = self.context.folds.made[op]
        source, *given = args
        assert isinstance(source, tuple)
        env = dict(zip((*fold.captured, *fold.state), given, strict=True))
        for x in source:
            env |= dict(zip(fold.state, [self.run(t, {**env, fold.x: x}) for t in fold.after], strict=True))
        return env[fold.state[0]]

    def _text_method(self, method: str, sort: str, op: str, args: list[Value]) -> Value:
        def python(x: Value) -> Any:
            if not isinstance(x, tuple):
                return x
            return "".join(chr(c) for c in x if isinstance(c, int)) if all(isinstance(c, int) for c in x) else [python(y) for y in x]

        text, *rest = map(python, args)
        if method == "join":
            assert isinstance(args[1], tuple)
            rest = [[python(x) for x in args[1]]]
        try:
            found = getattr(text, method)(*rest)
        except (ValueError, TypeError, OverflowError):              # an argument that the obligations exclude
            return self.arbitrary(sort, op, *args)
        if method in ("partition", "rpartition"):
            return (self.theory.datatypes[sort][0].name, *(tuple(map(ord, part)) for part in found))
        if method in ("split", "rsplit", "splitlines"):
            return tuple(tuple(map(ord, part)) for part in found)
        return tuple(map(ord, found)) if isinstance(found, str) else found

    def _table(self, name: str, op: str, sort: str, args: list[Value]) -> Value:
        if name == "empty":
            return ()
        table = _entries(args[0])
        match name, args[1:]:
            case "has", [k]:
                return k in table
            case "get", [k]:                    # where nothing is, all dictionaries have the same value
                return table[k] if k in table else self.arbitrary(sort, op, k)
            case "keys", _:
                return tuple(table)
            case "values", _:
                return tuple(table.values())
            case "place", [k] if k in table:
                return list(table).index(k)
            case "set", [k, v]:
                return tuple({**table, k: v}.items())
            case "without", [k]:
                return tuple((j, v) for j, v in table.items() if j != k)
            case "merged", [other]:
                return tuple({**table, **_entries(other)}.items())
            case "same", [other]:
                return table == _entries(other)
            case _:
                return self.arbitrary(sort, op, *args)

    def _set(self, name: str, op: str, sort: str, args: list[Value]) -> Value:
        if name == "void":
            return frozenset()
        first = args[0]
        if name == "of" and isinstance(first, tuple):
            return frozenset(first)
        assert isinstance(first, frozenset)
        row = sorted(first, key=lambda x: repr((self.junk, x)))
        match name, args[1:]:
            case "in", [x]:
                return x in first
            case "add", [x]:
                return first | {x}
            case "without", [x]:
                return first - {x}
            case "union", [frozenset(t)]:
                return first | t
            case "both", [frozenset(t)]:
                return first & t
            case "minus", [frozenset(t)]:
                return first - t
            case "differ", [frozenset(t)]:
                return first ^ t
            case "subset", [frozenset(t)]:
                return first <= t
            case "equal", [t]:
                return first == t
            case "card", _:
                return len(first)
            case "listed", _:
                return tuple(row)
            case "place", [x] if x in first:
                return row.index(x)
            case _:
                return self.arbitrary(sort, op, *args)

    def size(self, sort: str, value: Value) -> int:
        theory = self.theory
        if sort in theory.elements:
            assert isinstance(value, tuple)
            return sum(1 + self.size(theory.elements[sort], v) for v in value)
        if sort in theory.maps:
            key, item = theory.maps[sort]
            return sum(1 + self.size(key, k) + self.size(item, v) for k, v in _entries(value).items())
        if sort in theory.sets:
            assert isinstance(value, frozenset)
            return sum(1 + self.size(theory.sets[sort], v) for v in value)
        if sort not in theory.datatypes:
            return 0
        assert isinstance(value, tuple)
        case = next(c for c in theory.datatypes[sort] if c.name == value[0])
        parts = [self.size(s, v) for (_, s), v in zip(case.fields, value[1:], strict=True)]
        return sum(parts) if sort.startswith("Union<") else sum(1 + p for p in parts)

    def _builtin(self, name: str, op: str, sort: str, args: list[Value]) -> Value:
        if op == DIGIT_LIMIT:
            return 10**4300
        if name == "flat":
            return tuple(x for row in args[0] if isinstance(row, tuple) for x in row) if isinstance(args[0], tuple) else ()
        if op.startswith("format("):
            return self._text_method("__format__", sort, op, args)
        if name == "str":
            return self._text_method(op.partition(".")[2].partition("(")[0], sort, op, args)
        if name == "bitand" and isinstance(args[0], int) and isinstance(args[1], int):
            return args[0] & args[1]
        if name == "power_of_two" and isinstance(args[0], int) and args[0] >= 0:
            return 1 << args[0]
        if name == "size":
            return self.size(op.partition(".")[2], args[0])
        if op.partition(".")[2] in self.theory.maps:
            return self._table(name, op, sort, args)
        if op.partition(".")[2] in self.theory.sets:
            return self._set(name, op, sort, args)
        match name, args:
            case "nil", _:
                return ()
            case "range", [int(a), int(b)]:
                return tuple(range(a, b))
            case "digits", [int(n)]:
                return tuple(map(ord, str(n)))
            case "floordiv" | "floormod", [int(a), int(b)] if b != 0:
                return a // b if name == "floordiv" else a % b
            case "repeated", [tuple(s), int(n)]:
                return s * n
            case "filled", [x, int(n)]:
                return (x,) * n
            case "len", [tuple(s)]:
                return len(s)
            case "at", [tuple(s), int(i)] if 0 <= i < len(s):
                return s[i]
            case "append", [tuple(s), x]:
                return (*s, 7 if _is_no_character(sort, x) else x)
            case "concat", [tuple(s), tuple(t)]:
                return s + t
            case "take", [tuple(s), int(n)] if 0 <= n <= len(s):
                return s[:n]
            case "drop", [tuple(s), int(n)] if 0 <= n <= len(s):
                return s[n:]
            case "update", [tuple(s), int(i), x]:
                return (*s[:i], x, *s[i + 1:]) if 0 <= i < len(s) else s
            case "equal", [s, t]:
                return s == t
            case "contains", [tuple(s), x]:
                return x in s
            case "first", [tuple(s), x] if x in s:
                return s.index(x)
            case "cut", [tuple(s), int(i)] if 0 <= i < len(s):
                return s[:i] + s[i + 1:]
            case "origin", _:                       # says which lists to compare, and nothing about them
                return 0
            case "chosen", [tuple(marks), tuple(s), _]:
                return tuple(x for m, x in zip(marks, s, strict=False) if m)
            case "marked", [tuple(marks), _]:
                return sum(m is True for m in marks)
            case "count", [tuple(s), x]:
                return s.count(x)
            case "characters", [tuple(s)]:
                return all(len(x) == 1 for x in s if isinstance(x, tuple))
            case "distinct", [tuple(s)]:
                return all(x not in s[:i] for i, x in enumerate(s))
            case "reversed", [tuple(s)]:
                return s[::-1]
            case "sorted", [tuple(s)]:
                return tuple(sorted(s, key=lambda x: (0, x) if isinstance(x, int) else (1, x)))
            case "is_heap", [tuple(s)]:
                return heap_ordered(s)
            case "heappush" | "heappop" | "heapify", [tuple(s), *others] if s or name != "heappop":
                heap: list[Any] = [*s]
                if name == "heappush":
                    heappush(heap, others[0])
                else:
                    (heappop if name == "heappop" else heapify)(heap)
                return tuple(heap)
            case "bisect_left" | "bisect_right", [tuple(s), x]:
                if isinstance(x, tuple) and x and isinstance(x[0], str) and s and isinstance(s[0], tuple) and x[0] != s[0][0]:               # the first elements of a longer tuple
                    s, x = tuple(y[1:] for y in s if isinstance(y, tuple)), x[1:]
                return (bisect_left if name == "bisect_left" else bisect_right)(cast(Sequence[Any], s), x)
            case "sum" | "total", [tuple(s), *_]:
                return sum(x for x in s if isinstance(x, int))
            case "min" | "max", [tuple(s)] if s:
                numbers = [x for x in s if isinstance(x, int)]
                return min(numbers) if name == "min" else max(numbers)
            case "zip", [tuple(s), tuple(t)] if len(s) == len(t):
                pair = self.theory.datatypes[self.theory.elements[sort]][0].name
                return tuple((pair, x, y) for x, y in zip(s, t, strict=True))
            case "lt", [tuple(s), tuple(t)]:
                return s < t
            case "within", [tuple(s), tuple(t)]:
                return any(t[i:i + len(s)] == s for i in range(len(t) - len(s) + 1))
            case "numeric", [tuple(s)]:
                return _number(s) is not None
            case "number", [tuple(s)] if (number := _number(s)) is not None:
                return number
            case _:
                if op not in self.theory.functions:
                    raise NotImplementedError(op)
                return self.arbitrary(sort, op, *args)


def _entries(table: Value) -> dict[Value, Value]:
    assert isinstance(table, tuple)
    return dict(e for e in table if isinstance(e, tuple) and len(e) == 2)


def _is_no_character(sort: str, x: Value) -> bool:
    return sort == TEXT and isinstance(x, int) and not 0 <= x < CODE_POINTS


def _number(text: tuple[Value, ...]) -> int | None:
    try:
        return int("".join(chr(c) for c in text if isinstance(c, int)))
    except ValueError:
        return None
