"""Terms of first-order logic, and their SMT-LIB text."""
from __future__ import annotations

import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from itertools import count, islice
from typing import Literal

LARGE = 1_000                   # parts of a term that is not worth simplifying
MOST_BITS = 13_000              # Python writes integers of up to 4300 digits as text

type Kind = Literal["app", "var", "forall", "exists"]

BOOL, INT = "Bool", "Int"
_BUILTIN = frozenset({"+", "-", "*", "div", "mod", "ite"})          # what the solver computes and does not match
_SIMPLE = re.compile(r"[A-Za-z~!@$%^&*_+=<>.?/-][0-9A-Za-z~!@$%^&*_+=<>.?/-]*")


class Term:
    """An application of `op`, a variable, or a quantifier over `bound` with the body as its only argument.

    The hash is computed once, so that large terms with shared parts can be dictionary keys.
    """
    __slots__ = ("_hash", "args", "bound", "kind", "op", "patterns", "sort", "text", "uses")
    kind: Kind
    text: str | None                                            # in every query, for a term without numbered names
    uses: Uses | None

    def __init__(self, op: str, args: tuple[Term, ...], sort: str, kind: Kind = "app", bound: tuple[Term, ...] = (),
                 patterns: tuple[tuple[Term, ...], ...] = ()) -> None:
        self.op, self.args, self.sort, self.kind, self.bound, self.patterns = op, args, sort, kind, bound, patterns
        self._hash = hash((op, args, sort, kind, bound))
        self.text = self.uses = None

    def __hash__(self) -> int:
        return self._hash

    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        return isinstance(other, Term) and self._hash == other._hash and self.op == other.op \
            and self.sort == other.sort and self.kind == other.kind and self.args == other.args \
            and self.bound == other.bound

    def __repr__(self) -> str:
        return smt(self)

    def __add__(self, other: Term | int) -> Term:
        return add(self, _term(other))

    def __sub__(self, other: Term | int) -> Term:
        return sub(self, _term(other))

    def __le__(self, other: Term | int) -> Term:
        return compare("<=", self, _term(other))

    def __lt__(self, other: Term | int) -> Term:
        return compare("<", self, _term(other))


def _term(value: Term | int) -> Term:
    return num(value) if isinstance(value, int) else value


# --- constructors, which simplify where that is cheap ----------------------------------------------------

class Unsupported(Exception):
    """The verifier has no model of this construct yet."""


def app(op: str, args: Sequence[Term], sort: str) -> Term:
    return Term(op, tuple(args), sort)


def var(name: str, sort: str) -> Term:
    return Term(name, (), sort, "var")


def num(value: int) -> Term:
    if value.bit_length() > MOST_BITS:
        raise Unsupported(f"an integer of more than {MOST_BITS} bits")
    return Term(str(value), (), INT)


TRUE, FALSE = Term("true", (), BOOL), Term("false", (), BOOL)


def truth(value: bool) -> Term:
    return TRUE if value else FALSE


def value_of(term: Term) -> int | None:
    """The value of an integer literal."""
    if term.kind != "app" or term.args or term.sort != INT or not term.op.lstrip("-").isdigit():
        return None
    return int(term.op)


def add(a: Term, b: Term) -> Term:
    x, y = value_of(a), value_of(b)
    if x is not None and y is not None:
        return num(x + y)
    if x == 0 or y == 0:
        return b if x == 0 else a
    if y is not None and a.op == "+" and len(a.args) == 2 and (z := value_of(a.args[1])) is not None:
        return add(a.args[0], num(y + z))
    return app("+", (a, b), INT)


def sub(a: Term, b: Term) -> Term:
    y = value_of(b)
    if a == b:
        return num(0)
    return add(a, num(-y)) if y is not None else app("-", (a, b), INT)


def mul(a: Term, b: Term) -> Term:
    x, y = value_of(a), value_of(b)
    if x is not None and y is not None:
        return num(x * y)
    if x == 1 or y == 1:
        return b if x == 1 else a
    return app("*", (a, b), INT)


def is_product(term: Term) -> bool:
    """Whether it is a product of two unknowns. The solver has no complete method for these."""
    return term.op == "*" and term.kind == "app" and value_of(term.args[0]) is None and value_of(term.args[1]) is None


def compare(op: str, a: Term, b: Term) -> Term:
    x, y = value_of(a), value_of(b)
    if x is not None and y is not None:
        return truth(x <= y if op == "<=" else x < y)
    if a == b:
        return truth(op == "<=")
    return app(op, (a, b), BOOL)


def eq(a: Term, b: Term) -> Term:
    if a == b:
        return TRUE
    x, y = value_of(a), value_of(b)
    if x is not None and y is not None:
        return FALSE
    if TRUE in (a, b):
        return b if a == TRUE else a
    if FALSE in (a, b):
        return not_(b if a == FALSE else a)
    return app("=", (a, b), BOOL)


def not_(a: Term) -> Term:
    if a in (TRUE, FALSE):
        return truth(a == FALSE)
    return a.args[0] if a.op == "not" and a.kind == "app" else app("not", (a,), BOOL)


def conjuncts(term: Term) -> tuple[Term, ...]:
    return term.args if term.op == "and" and term.kind == "app" else (term,)


def and_(parts: Iterable[Term]) -> Term:
    flat = tuple(dict.fromkeys(p for part in parts for p in conjuncts(part) if p != TRUE))
    if FALSE in flat:
        return FALSE
    return TRUE if not flat else flat[0] if len(flat) == 1 else app("and", flat, BOOL)


def or_(parts: Iterable[Term]) -> Term:
    flat = tuple(dict.fromkeys(q for p in parts for q in (p.args if p.op == "or" and p.kind == "app" else (p,))
                               if q != FALSE))
    if TRUE in flat:
        return TRUE
    return FALSE if not flat else flat[0] if len(flat) == 1 else app("or", flat, BOOL)


def implies(a: Term, b: Term) -> Term:
    if a == TRUE or b == TRUE or a == b:
        return b if a == TRUE else TRUE
    if a == FALSE:
        return TRUE
    return not_(a) if b == FALSE else app("=>", (a, b), BOOL)


def ite(condition: Term, a: Term, b: Term) -> Term:
    if a == b or condition == TRUE:
        return a
    if condition == FALSE:
        return b
    if a.sort == BOOL:
        if a in (TRUE, condition):
            return or_((condition, b))
        if b in (FALSE, condition):
            return and_((condition, a))
        if a == FALSE:
            return and_((not_(condition), b))
        if b == TRUE:
            return implies(condition, a)
    return app("ite", (condition, a, b), a.sort)


def quantify(kind: Literal["forall", "exists"], bound: Sequence[Term], body: Term,
             patterns: Sequence[tuple[Term, ...]] = ()) -> Term:
    if not bound or body in (TRUE, FALSE):
        return body
    return Term(kind, (body,), BOOL, kind, tuple(bound), tuple(patterns))


# --- traversal --------------------------------------------------------------------------------------------

def subterms(roots: Iterable[Term]) -> Iterator[Term]:
    """Every distinct subterm, including those of patterns."""
    seen: set[Term] = set()
    stack = list(roots)
    while stack:
        term = stack.pop()
        if term in seen:
            continue
        seen.add(term)
        yield term
        stack.extend(term.args)
        for pattern in term.patterns:
            stack.extend(pattern)


class Uses:
    """The symbols in a term in the order in which `subterms` meets them, each with its sort if it can be a constant, and all sorts."""
    __slots__ = ("sorts", "symbols")

    def __init__(self, term: Term) -> None:
        symbols: dict[str, str | None] = {}
        sorts: set[str] = set()
        for t in subterms((term,)):
            sorts.add(t.sort)
            sorts.update(v.sort for v in t.bound)
            if t.kind == "app":
                symbols.setdefault(t.op, None if t.args or t in (TRUE, FALSE) or value_of(t) is not None else t.sort)
        self.symbols, self.sorts = symbols, frozenset(sorts)


def uses(term: Term) -> Uses:
    if term.uses is None:
        term.uses = Uses(term)
    return term.uses


def variables(term: Term) -> tuple[Term, ...]:
    """The free variables, in the order of their first use."""
    return tuple(t for t in unknowns((term,)) if t.kind == "var")


def unknowns(terms: Iterable[Term]) -> tuple[Term, ...]:
    """The free variables and the constants `name!number` of a proof, in the order of their first use."""
    found: dict[Term, None] = {}
    seen: set[tuple[Term, frozenset[Term]]] = set()             # large terms share most of their parts

    def visit(t: Term, hidden: frozenset[Term]) -> None:
        if t.args:
            if (t, hidden) in seen:
                return
            seen.add((t, hidden))
        if t.kind == "var":
            if t not in hidden:
                found.setdefault(t)
            return
        if not t.args and "!" in t.op:
            found.setdefault(t)
        inner = hidden | frozenset(t.bound) if t.bound else hidden
        for arg in t.args:
            visit(arg, inner)

    for term in terms:
        visit(term, frozenset())
    return tuple(found)


def length(term: Term) -> int:
    """The number of operations in the text of a term. Parts that it shares count each time."""
    known: dict[Term, int] = {}

    def visit(t: Term) -> int:
        if t not in known:
            known[t] = 1 + sum(map(visit, t.args))
        return known[t]

    return visit(term)


def number_of(term: Term) -> int | None:
    """The number of a constant that `Context.fresh` made."""
    _, mark, number = term.op.rpartition("!")
    return int(number) if mark and not term.args and term.kind == "app" and number.isdigit() else None


def captures(terms: Sequence[Term], params: Iterable[Term]) -> tuple[Term, ...]:
    """What terms use besides their parameters: the largest subterms without a parameter, in the order of their first use.

    `f(g(a), x)` uses `g(a)` and not `a`: then it stays the same function of `x` if `a` changes and `g(a)` does not.
    Arithmetic and conditions are looked into, because the solver does not find them by matching, and so are numbers that are computed
    from them. `xs[:n + 1]` stays whole: a list that is known to equal it gives the same function.
    """
    inside = {*params, *(b for t in subterms(terms) for b in t.bound)}
    known: dict[Term, tuple[bool, bool, bool]] = {}             # whether it can be captured, has to be, and has no parameter

    def judge(t: Term) -> tuple[bool, bool, bool]:
        if t not in known:
            parts = [judge(a) for a in t.args]
            computed = bool(t.args) and (t.sort == BOOL or t.op in _BUILTIN)
            closed = t not in inside and not t.bound and all(p[2] for p in parts)
            free = closed and not computed and (t.sort != INT or all(p[0] for p in parts))
            known[t] = free, t.kind == "var" or not t.args and "!" in t.op or any(p[1] for p in parts), closed
        return known[t]

    found: dict[Term, None] = {}
    seen: set[Term] = set()

    def visit(t: Term) -> None:
        if t in seen:
            return
        seen.add(t)
        free, needed, _ = judge(t)
        if free and needed:
            found.setdefault(t)
        elif needed:
            for arg in t.args:
                visit(arg)

    for term in terms:
        visit(term)
    return tuple(found)


def substitute(term: Term, mapping: dict[Term, Term]) -> Term:
    """Replace subterms. A quantifier whose variable is free in one of the new terms gets another variable.

    A variable that a quantifier binds again is another one inside it, and stays.
    """
    done: dict[Term, Term] = {}
    free = frozenset(v for new in mapping.values() for v in variables(new))

    def visit(t: Term) -> Term:
        if t in mapping or not t.args:
            return mapping.get(t, t)
        if not mapping.keys().isdisjoint(t.bound):
            return substitute(t, {old: new for old, new in mapping.items() if old not in t.bound})
        if not free.isdisjoint(t.bound):
            taken = free | frozenset(subterms([t]))
            return visit(_renamed(t, {v: _unused(v, taken) for v in t.bound if v in free}))
        if t not in done:
            patterns = tuple(tuple(visit(p) for p in pattern) for pattern in t.patterns)
            done[t] = Term(t.op, tuple(visit(a) for a in t.args), t.sort, t.kind, t.bound, patterns)
        return done[t]

    return visit(term)


def _renamed(t: Term, names: dict[Term, Term]) -> Term:
    """A quantifier with other names for its variables."""
    patterns = tuple(tuple(substitute(p, names) for p in pattern) for pattern in t.patterns)
    return Term(t.op, (substitute(t.args[0], names),), t.sort, t.kind, tuple(names.get(v, v) for v in t.bound), patterns)


def apart(term: Term, names: Iterable[Term]) -> Term:
    """The term, where no quantifier binds one of these variables again."""
    outer = frozenset(names)
    if not any(outer.intersection(t.bound) for t in subterms([term])):
        return term
    taken = outer.union(subterms([term]))
    return rewrite(term, lambda t: _renamed(t, {v: _unused(v, taken) for v in t.bound if v in outer}) if outer.intersection(t.bound) else None)


def _unused(v: Term, taken: frozenset[Term]) -> Term:
    return next(new for i in count(1) if (new := var(f"{v.op}.{i}", v.sort)) not in taken)


def settled(term: Term) -> Term:
    """Without the tests that the ones around them decide: `ite(p, a, ite(p, b, c))` is `ite(p, a, c)`."""
    if sum(1 for _ in islice(subterms((term,)), LARGE)) == LARGE:
        return term
    done: dict[tuple[Term, frozenset[tuple[Term, bool]]], Term] = {}

    def visit(t: Term, known: Mapping[Term, bool]) -> Term:
        if t in known:
            return truth(known[t])
        if t.kind != "app" or not t.args:
            return t
        key = t, frozenset(known.items())
        if key not in done:
            done[key] = simpler(t, known)
        return done[key]

    def simpler(t: Term, known: Mapping[Term, bool]) -> Term:
        if t.op == "ite":
            test = visit(t.args[0], known)
            return ite(test, *(visit(t.args[1 + n], {**known, **_decided(test, n == 0)}) if test != truth(n == 1) else t.args[1 + n] for n in range(2)))
        if t.op in ("and", "or"):
            parts: list[Term] = []
            for part in t.args:
                parts.append(visit(part, known))
                known = {**known, **_decided(parts[-1], t.op == "and")}
            return and_(parts) if t.op == "and" else or_(parts)
        if t.op == "not":
            return not_(visit(t.args[0], known))
        args = tuple(visit(a, known) for a in t.args)
        return t if args == t.args else Term(t.op, args, t.sort)

    return visit(term, {})


def _decided(test: Term, holds: bool) -> dict[Term, bool]:
    """The tests that are decided if this one is."""
    if test.op == "not":
        return _decided(test.args[0], not holds)
    found = {test: holds}
    if test.op == ("and" if holds else "or"):
        for part in test.args:
            found |= _decided(part, holds)
    return found


def rewrite(term: Term, rule: Callable[[Term], Term | None]) -> Term:
    """Replace subterms from the outside inwards. The rule says by what, or None to look further inside."""
    done: dict[Term, Term] = {}

    def visit(t: Term) -> Term:
        if t not in done:
            new = rule(t)
            if new is not None:
                done[t] = visit(new)
            elif t.args:
                patterns = tuple(tuple(visit(p) for p in pattern) for pattern in t.patterns)
                done[t] = Term(t.op, tuple(visit(a) for a in t.args), t.sort, t.kind, t.bound, patterns)
            else:
                done[t] = t
        return done[t]

    return visit(term)


def offset(term: Term, x: Term) -> tuple[int, Term] | None:
    """`sign` and `rest` if the term is `sign * x + rest`, and `rest` does not contain `x`."""
    if term == x:
        return 1, num(0)
    if term.op not in ("+", "-") or len(term.args) != 2:
        return None
    a, b = term.args
    inside = [x in variables(t) for t in (a, b)]
    if inside == [True, False] and (found := offset(a, x)) is not None:
        return found[0], found[1] + b if term.op == "+" else found[1] - b
    if inside == [False, True] and (found := offset(b, x)) is not None:
        return (found[0], a + found[1]) if term.op == "+" else (-found[0], a - found[1])
    return None


# --- text -------------------------------------------------------------------------------------------------

def symbol(name: str) -> str:
    return name if _SIMPLE.fullmatch(name) or name.startswith("(_ ") else f"|{name}|"


def numbered(name: str) -> bool:
    """Whether a query numbers a name by its first use."""
    return "!" in name or name.partition(".")[0] in ("image", "fold", "function", "text") or ".image." in name


class Printer:
    """The text of terms. Large terms share most of their parts, and most parts are the same in all queries."""

    def __init__(self) -> None:
        self.names: dict[str, str] = {}
        self.done: dict[int, str] = {}                          # equal terms can have different patterns

    def name(self, name: str) -> str:
        if name not in self.names:
            self.names[name] = symbol(name)
        return self.names[name]

    def text(self, t: Term) -> str:
        """The caller keeps the term: the printer knows its parts by their identity."""
        found = t.text or self.done.get(id(t))
        if found is None:
            found = self._text(t)
            parts = (*t.args, *t.bound, *(p for pattern in t.patterns for p in pattern))
            if (t.bound or not numbered(t.op)) and all(p.text is not None for p in parts):
                t.text = found
            else:
                self.done[id(t)] = found
        return found

    def _text(self, t: Term) -> str:
        if t.bound:
            bound = " ".join([f"({self.text(v)} {symbol(v.sort)})" for v in t.bound])
            body = self.text(t.args[0])
            if t.patterns:
                body = f"(! {body} {' '.join([f':pattern ({' '.join([self.text(p) for p in pattern])})' for pattern in t.patterns])})"
            return f"({t.kind} ({bound}) {body})"
        if not t.args:
            value = value_of(t)
            if value is None:
                return self.name(t.op)
            return str(value) if value >= 0 else f"(- {-value})"
        return f"({self.name(t.op)} {' '.join([self.text(a) for a in t.args])})"


def smt(term: Term) -> str:
    return Printer().text(term)
