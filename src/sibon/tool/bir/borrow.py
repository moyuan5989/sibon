"""Ownership and the borrow rule on BIR.

The analysis runs forward over the statements. For each name that holds a mutable value it tracks whether
the name may own the value and which places it may be a view of. A write to a place breaks the views that
overlap it; using a broken view is the error, so no separate liveness analysis is needed.

A read-only parameter is a view of a place outside the function, which nothing here can write.
"""
from __future__ import annotations

import ast
import itertools
from collections.abc import Callable, Generator, Iterable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from typing import Literal

from sibon.tool.bir import ir
from sibon.tool.diag import Diagnostic, Fix
from sibon.tool.source import SourceFile, Span

type Overlap = Literal["no", "maybe", "yes"]


@dataclass(frozen=True, slots=True)
class Status:
    """What a name may hold. After control paths meet, more than one of these can apply."""
    owner: Literal["own", "mut"] | None = "own"
    views: frozenset[ir.Place] = frozenset()
    moved: Span | None = None           # where the value was handed over
    broken: Span | None = None          # where a place that the name views was changed, so that it can refer to something else
    old: Span | None = None             # where the object was changed to which the name still refers

    def join(self, other: Status) -> Status:
        return Status(self.owner or other.owner, self.views | other.views, self.moved or other.moved,
                      self.broken or other.broken, self.old or other.old)


OWNED = Status()
type State = Mapping[str, Status]


@dataclass(frozen=True, slots=True)
class Disjoint:
    """An obligation: two places of one call differ in the values of their indices."""
    first: ir.Place
    second: ir.Place
    span: Span


@dataclass(frozen=True, slots=True)
class Borrow:
    places: tuple[ir.Place, ...]
    kind: Literal["ro", "mut", "move"]
    span: Span
    direct: bool = True             # named by the operand itself, not through a view


@dataclass(frozen=True, slots=True)
class LoopBorrow:
    places: tuple[ir.Place, ...]
    span: Span
    element: ir.Place | None = None     # the one of this round, which can change itself

    def allows(self, place: ir.Place, inside: bool) -> bool:
        """Whether the loop goes on as before after this change."""
        if (own := self.element) is not None and place.root == own.root and place.path[:len(own.path)] == own.path:
            return inside or len(place.path) > len(own.path)
        return not any(overlap(place, p) != "no" for p in self.places)


@dataclass
class _Loop:
    breaks: list[State] = field(default_factory=list[State])
    continues: list[State] = field(default_factory=list[State])


# What a binding target receives: an immutable or new value, views, or a new tuple of such parts.
type Source = None | tuple[ir.Place, ...] | Parts


@dataclass(frozen=True, slots=True)
class Parts:
    items: tuple[Source, ...]


def overlap(first: ir.Place, second: ir.Place) -> Overlap:
    if first.root != second.root:
        return "no"
    certain = True
    for a, b in zip(first.path, second.path):
        if a == b and not (isinstance(a, ir.At) and a.index is None):
            continue
        if isinstance(a, ir.At) and isinstance(b, ir.At):
            if _differ(a.index, b.index):
                return "no"
            certain = False
        elif isinstance(a, ir.At) or isinstance(b, ir.At):
            certain = False
        else:
            return "no"
    return "yes" if certain else "maybe"


def _differ(a: ir.Const | ir.Use | ir.Global | None, b: ir.Const | ir.Use | ir.Global | None) -> bool:
    """Whether two literal indices certainly select different elements."""
    if not isinstance(a, ir.Const) or not isinstance(b, ir.Const) or a.value == b.value:
        return False
    if isinstance(a.value, int) and isinstance(b.value, int):
        return (a.value < 0) == (b.value < 0)
    return True


def _widened(known: frozenset[ir.Place], views: frozenset[ir.Place]) -> frozenset[ir.Place]:
    """The views of a name after another round of a loop.

    In `while ...: node = node.next` each round adds a longer one: `n.next`, `n.next.next` and so on. Those that extend
    a known one become one that stands for everything below it, so the analysis ends.
    """
    found = set(known)
    for view in views - known:
        shorter = [k for k in known if k.root == view.root and view.path[:len(k.path)] == k.path]
        if not any(k.open for k in shorter):
            found.add(replace(min(shorter, key=lambda k: len(k.path)), open=True) if shorter else view)
    return frozenset(found)


def join(states: Iterable[State | None]) -> State | None:
    live = [s for s in states if s is not None]
    if not live:
        return None
    result = dict(live[0])
    for state in live[1:]:
        for name, status in state.items():
            result[name] = result[name].join(status) if name in result else status
    return result


def check_borrows(src: SourceFile, bodies: Iterable[ir.FunctionBody], methods: Mapping[str, Fix | None] | None = None) -> tuple[list[Diagnostic], list[Disjoint]]:
    """`methods`: the methods that only read their object, each with the edit that lets it change the object, if it may."""
    diagnostics: list[Diagnostic] = []
    obligations: list[Disjoint] = []
    for body in bodies:
        checker = BorrowChecker(src)
        if methods is not None and body.name in methods:
            checker.reader = body.params[0].name, body.name.rpartition(".")[2], methods[body.name]
        checker.check(body)
        diagnostics += checker.diagnostics
        obligations += checker.obligations
    ordered = sorted(dict.fromkeys(diagnostics), key=lambda d: (d.span.line, d.span.col, d.code))
    return ordered, list(dict.fromkeys(obligations))


class BorrowChecker:
    def __init__(self, src: SourceFile) -> None:
        self.src = src
        self.diagnostics: list[Diagnostic] = []
        self.obligations: list[Disjoint] = []
        self.silent = False
        self.reader: tuple[str, str, Fix | None] | None = None      # `self`, the name of the method, and its edit
        self.state: State | None = {}
        self.loop_borrows: list[LoopBorrow] = []
        self.loops: list[_Loop] = []
        self.sinks: list[list[State]] = [[]]        # states in which an exception can leave the enclosing `try`

    def check(self, fn: ir.FunctionBody) -> None:
        self.state = {p.name: self.parameter(p) for p in fn.params if p.mutable}
        self.block(fn.body)

    @staticmethod
    def parameter(param: ir.Param) -> Status:
        if param.mode == "ro":
            return _outside(param.name)
        return Status("mut" if param.mode == "mut" else "own")

    # --- reporting --------------------------------------------------------------------------------------

    def report(self, code: str, span: Span, message: str, fix: Fix | None = None) -> None:
        if not self.silent:
            self.diagnostics.append(Diagnostic(code, span, message, fix))

    @contextmanager
    def quiet(self) -> Generator[None]:
        saved, self.silent = self.silent, True
        try:
            yield
        finally:
            self.silent = saved

    # --- names and places ---------------------------------------------------------------------------------

    def status(self, name: str) -> Status:
        assert self.state is not None
        return self.state.get(name, OWNED)

    def set(self, name: str, status: Status) -> None:
        assert self.state is not None
        self.state = {**self.state, name: status}

    def resolve(self, place: ir.Place) -> tuple[ir.Place, ...]:
        """The places of owners that a place denotes, with views followed."""
        status = self.status(place.root)
        found = [v.then(*place.path) for v in sorted(status.views, key=repr)]
        return tuple(found + [place] if status.owner is not None or not found else found)

    def read(self, place: ir.Place, span: Span) -> bool:
        """Check that the value a place is reached through is still there."""
        status = self.status(place.root)
        name = _shown(place.root)
        if status.moved is not None:
            self.report("S501", span, f"{name} was handed over on line {status.moved.line}; use a copy, or give the "
                                      f"name a new value first")
        elif (changed := status.broken or status.old) is not None:
            self.report("S502", span, f"{name} refers to part of a value that was changed on line {changed.line}; "
                                      f"read it again, or finish using it before the change")
        else:
            return True
        self.set(place.root, OWNED)             # one report per mistake
        return False

    def write(self, place: ir.Place, span: Span, what: str, inside: bool = False) -> None:
        """A move or rebinding of an owner's place, or a change `inside` the object there.

        Names for the objects around what changes still refer to them, and so do those for an object that changes itself. Names
        for something in it can refer to what it no longer has.
        """
        for borrow in self.loop_borrows:
            if not borrow.allows(place, inside):
                self.report("S502", span, f"{_shown(place.root)} is {what} while the loop on line {borrow.span.line} "
                                          f"iterates over it; iterate over a copy such as `tuple(...)`")
                break
        assert self.state is not None
        for name, status in self.state.items():
            if status.broken is None and (reached := [v for v in status.views if overlap(place, v) != "no"]):
                refers = all(not v.open and len(v.path) < len(place.path) + inside for v in reached)
                self.set(name, replace(status, old=span) if refers else replace(status, broken=span))

    def again(self, name: str, place: ir.Place) -> None:
        """A name is read again. That is what it refers to if this is its only place, and if the place is not one of a name that is old."""
        status, root = self.status(name), self.status(place.root)
        if status.owner is None and status.views <= {_forget_indices(p) for p in self.resolve(place)} and root.broken is root.old is root.moved is None:
            self.set(name, replace(status, old=None))

    def writable(self, place: ir.Place, span: Span) -> bool:
        status = self.status(place.root)
        if not status.views:
            return True
        name = _shown(place.root)
        if status.owner is not None:
            self.report("S507", span, f"{name} is a value of its own on one path and a borrowed one on another, so it "
                                      f"cannot be changed or handed over; use two names")
        elif self.reader is not None and place.root == self.reader[0]:
            _, method, fix = self.reader
            if not any(d.code == "S509" for d in self.diagnostics):     # once for each method
                self.report("S509", span, f"`{method}` changes {name}, so it has to be `@mutating`" if fix is not None
                            else f"`{method}` only reads {name}; make the change in a `@mutating` method", fix)
        elif any(v.root.startswith("@") for v in status.views):
            self.report("S505", span, f"{name} is read-only here: it belongs to the caller. Take a `Mut[...]` "
                                      f"parameter to change it")
        else:
            self.report("S505", span, f"{name} can refer to more than one object here, so it is read-only; make the change through the full "
                                      f"path from the variable that owns it")
        return False

    def consumable(self, use: ir.Use, span: Span) -> bool:
        """Whether the value of a place can be handed over."""
        if use.place.path:
            self.report("S506", span, "an element cannot be handed over while its container keeps it; use `pop`, a swap, "
                                      "or `clone(...)`")
            return False
        name = _shown(use.place.root)
        status = self.status(use.place.root)
        if status.views and status.owner is not None:
            return self.writable(use.place, span)
        if status.views or status.owner == "mut":
            self.report("S504", span, f"{name} is borrowed, so it cannot be returned, stored or handed over; use "
                                      f"`clone(...)`")
            return False
        return True

    # --- operands -----------------------------------------------------------------------------------------

    def activate(self, args: Sequence[ir.Arg], span: Span, replaced: bool = False) -> None:
        """Read all operands, then start their borrows and moves together. `replaced`: what changes gets another object."""
        borrows: list[Borrow] = []
        for arg in args:
            self.operand(arg, span, borrows)
        for i, first in enumerate(borrows):
            for second in borrows[i + 1:]:
                self.exclusive(first, second)
        for borrow in borrows:
            if borrow.kind == "ro":
                continue
            for place in borrow.places:
                self.write(place, borrow.span, "changed" if borrow.kind == "mut" else "handed over", borrow.kind == "mut" and not replaced)
                if borrow.kind == "move":
                    self.set(place.root, Status(None, moved=borrow.span))

    def operand(self, arg: ir.Arg, span: Span, borrows: list[Borrow]) -> None:
        match arg:
            case ir.Use(place, mode, where):
                at = where or span
                if not self.tracked(place.root) or not self.read(place, at) or mode == "copy":
                    return
                if mode == "mut":
                    if self.writable(place, at):
                        borrows.append(Borrow((place,), "mut", at))
                elif mode == "move" or (mode == "take" and self.is_owned_name(place)):
                    if self.consumable(arg, at):
                        borrows.append(Borrow((place,), "move", at))
                else:
                    borrows.append(self.shared(place, at))
            case ir.BoundMethod(receiver):
                self.operand(receiver, span, borrows)
            case ir.Closure():
                for name in arg.captures:
                    if self.tracked(name) and self.read(ir.Place(name), span):
                        borrows.append(self.shared(ir.Place(name), span))
                self.closure(arg, span)
            case ir.Iterate(source):
                for inner in ir.operands(source):
                    self.operand(inner, span, borrows)
            case _:
                pass

    def shared(self, place: ir.Place, span: Span) -> Borrow:
        places = self.resolve(place)
        return Borrow(places, "ro", span, places == (place,))

    def tracked(self, name: str) -> bool:
        return self.state is not None and name in self.state

    def is_owned_name(self, place: ir.Place) -> bool:
        status = self.status(place.root)
        return not place.path and status.owner == "own" and not status.views

    def exclusive(self, first: Borrow, second: Borrow) -> None:
        """Two operands of one operation, of which one is changed or handed over, may not overlap (S503)."""
        if first.kind == second.kind == "ro":
            return
        for a in first.places:
            for b in second.places:
                found = overlap(a, b)
                if found == "yes" or (found == "maybe" and "move" in (first.kind, second.kind)):
                    self.report("S503", second.span, "this argument overlaps another one that the call changes or takes "
                                                     "over; pass a copy")
                    return
                if found == "maybe" and not (first.direct and second.direct):
                    self.report("S503", second.span, "this argument can overlap another one that the call changes: one of them is "
                                                     "a view of an element; name both by their full paths, or pass a copy")
                    return
                if found == "maybe" and not self.silent:
                    self.obligations.append(Disjoint(a, b, second.span))

    def closure(self, closure: ir.Closure, span: Span) -> None:
        """A lambda body reads what it captures and hands over its result."""
        saved = self.state, self.loop_borrows, self.loops
        assert self.state is not None
        self.state = {n: _outside(n) if n in closure.captures else s for n, s in self.state.items()}
        self.state = {**self.state, **{p: _outside(p) for p in closure.params}}
        self.loop_borrows, self.loops = [], []
        self.sinks.append([])
        self.block(closure.body)
        self.activate((closure.result,), span)
        self.sinks.pop()
        self.state, self.loop_borrows, self.loops = saved

    # --- binding ------------------------------------------------------------------------------------------

    def bind(self, name: str, status: Status, span: Span) -> None:
        self.write(ir.Place(name), span, "assigned")
        self.set(name, status)

    def loaded(self, arg: ir.Arg, span: Span) -> Status:
        """The status of a name that receives an operand."""
        if not isinstance(arg, ir.Use) or arg.mode == "copy" or not self.tracked(arg.place.root):
            self.activate((arg,), span)
            return OWNED
        status = self.status(arg.place.root)
        if arg.mode == "take" and arg.place.root.startswith("%") and not arg.place.path \
                and status.moved is status.broken is status.old is None:
            return status              # the temporary is not used again, so the name takes its place
        borrowed = arg.mode == "ro" or (arg.mode == "take" and not self.is_owned_name(arg.place))
        places = frozenset(_forget_indices(p) for p in self.resolve(arg.place))
        self.activate((arg,), span)
        return Status(None, places) if borrowed else OWNED

    def bind_target(self, target: ir.Target, source: Source, span: Span) -> None:
        match target:
            case None:
                pass
            case ir.Bind(name, mutable, where):
                if mutable and isinstance(source, Parts):
                    self.report("S508", where or span, f"`{name}` would keep a temporary tuple that refers to a mutable "
                                                       f"value; unpack it, as in `for k, v in d.items()`")
                views = source if mutable and isinstance(source, tuple) else ()
                self.bind(name, Status(None, frozenset(views)) if views else OWNED, where or span)
            case _:
                for index, part in enumerate(target):
                    if isinstance(source, Parts):
                        inner = source.items[index]
                    elif source is None:
                        inner = None
                    else:
                        inner = tuple(p.then(ir.Item(index)) for p in source)
                    self.bind_target(part, inner, span)

    def elements(self, source: ir.Iterator) -> Source:
        """What an iterator yields."""
        match source:
            case ir.Elements(ir.Use(place, mode), what) if mode != "copy":
                each = tuple(_forget_indices(p).then(ir.At(None)) for p in self.resolve(place))
                return None if what == "keys" else Parts((None, each)) if what == "items" else each
            case ir.Enumerate(inner):
                return Parts((None, self.elements(inner)))
            case ir.Zip(sources):
                return Parts(tuple(self.elements(s) for s in sources))
            case ir.Reversed(inner):
                return self.elements(inner)
            case _:
                return None

    # --- statements ---------------------------------------------------------------------------------------

    def block(self, body: ir.Block) -> None:
        for stmt in body:
            if self.state is None:
                return
            self.may_raise()
            self.statement(stmt)
            self.may_raise()

    def may_raise(self) -> None:
        if self.state is not None:
            self.sinks[-1].append(self.state)

    def statement(self, stmt: ir.Statement) -> None:
        match stmt:
            case ir.Let(target, value, span):
                status = self.evaluate(value, span)
                if target is not None and self.state is not None:
                    self.bind(target, status, span)
            case ir.Unpack(targets, arg, span):
                status = self.loaded(arg, span)
                self.bind_target(targets, tuple(status.views) or None, span)
            case ir.Probe(place, _, span):
                if self.tracked(place.root):
                    self.read(place, span)
            case ir.Reached(name, _, span):
                if self.tracked(name):
                    self.read(ir.Place(name), span)
            case ir.Again(name, place):
                self.again(name, place)
            case ir.Store(place, arg, _, span):
                self.activate((ir.Use(place, "mut", span), arg), span, replaced=True)
            case ir.Swap(first, second, span):
                for place in (first, second):
                    self.activate((ir.Use(place, "mut", span),), span, replaced=True)
            case ir.If(condition, then, orelse, span):
                self.activate((condition,), span)
                before = self.state
                self.block(then)
                after, self.state = self.state, before
                self.block(orelse)
                self.state = join((after, self.state))
            case ir.While():
                self.while_loop(stmt)
            case ir.For(target, source, ghost, body, span):
                self.iterate(target, source, lambda: self.loop_body(ghost, body), span, stmt.element)
            case ir.Match():
                self.match(stmt)
            case ir.Try():
                self.try_statement(stmt)
            case ir.Raise(_, args, span):
                self.activate(args, span)
                self.sinks[-1].append(self.current())
                self.state = None
            case ir.Return(arg, span):
                # The loops that this leaves have finished with their iterables.
                saved, self.loop_borrows = self.loop_borrows, []
                self.activate((arg,), span)
                self.loop_borrows = saved
                self.sinks[-1].append(self.current())
                self.state = None
            case ir.Assert(condition, span):
                self.activate((condition,), span)
            case ir.Break():
                self.loops[-1].breaks.append(self.current())
                self.state = None
            case ir.Continue():
                self.loops[-1].continues.append(self.current())
                self.state = None
            case ir.Unreachable():
                self.state = None
            case ir.Ghost():
                self.ghost(stmt)

    def current(self) -> State:
        assert self.state is not None
        return self.state

    def evaluate(self, value: ir.Value, span: Span) -> Status:
        match value:
            case ir.Load(arg):
                return self.loaded(arg, span)
            case ir.Op(args=args) | ir.Call(args=args) | ir.CallValue(args=args) | ir.Build(args=args):
                self.activate(args, span)
            case ir.Each() | ir.Gather():
                self.activate(self.gathered(value, span), span)
            case ir.Comprehension():
                self.comprehension(value, 0, span)
            case ir.Old():
                raise AssertionError("specifications are not lowered with the program")
        if _can_raise(value):
            self.may_raise()                    # after the call has changed its arguments, and before its result is bound
        return OWNED

    def gathered(self, value: ir.Call | ir.Each | ir.Gather, span: Span) -> tuple[ir.Arg, ...]:
        """The operands of all children: they are borrowed at the same time."""
        match value:
            case ir.Call(args=args):
                return args
            case ir.Each():
                self.comprehension(value.elements, 0, span)
                return *(a for a in value.args if not isinstance(a, int)), *value.reads
            case ir.Gather():
                return tuple(a for child in value.children for a in self.gathered(child.call, span))

    def comprehension(self, value: ir.Comprehension, depth: int, span: Span) -> None:
        if depth == len(value.clauses):
            self.block(value.body)
            self.activate(value.parts, span)
            return
        clause = value.clauses[depth]
        self.block(clause.before)

        def body() -> None:
            for before, condition in clause.conditions:
                self.block(before)
                self.activate((condition,), span)
            self.comprehension(value, depth + 1, span)

        self.iterate(clause.target, clause.source, body, span)

    # --- loops --------------------------------------------------------------------------------------------

    def iterate(self, target: ir.Target, source: ir.Iterator, body: Callable[[], None], span: Span,
                element: ir.Element | None = None) -> None:
        borrows: list[Borrow] = []
        for arg in ir.operands(source):
            self.operand(arg, span, borrows)
        elements = self.elements(source)
        self.loop_borrows = [*self.loop_borrows, LoopBorrow(tuple(p for b in borrows for p in b.places), span, None if element is None else element.place)]

        def once() -> None:
            self.bind_target(target, elements, span)
            body()

        self.fixpoint(once, lambda: self.state)
        self.loop_borrows = self.loop_borrows[:-1]

    def while_loop(self, stmt: ir.While) -> None:
        exits: list[State | None] = []

        def once() -> None:
            self.block(stmt.test)
            self.activate((stmt.condition,), stmt.span)
            exits.append(self.state)
            if stmt.condition == ir.Const(False):
                self.state = None
            else:
                self.loop_body(stmt.ghost, stmt.body)

        # `while True` ends only with `break`.
        self.fixpoint(once, lambda: None if stmt.condition == ir.Const(True) else exits[-1])

    def fixpoint(self, once: Callable[[], None], exhausted: Callable[[], State | None]) -> None:
        """Run a loop body until its entry state is stable, then once more to report.

        `exhausted` is the state in which the loop ends without `break`. For an iterator that is the loop head.
        """
        entry = self.current()
        head: State = entry
        with self.quiet():
            for number in itertools.count():
                loop = self.run_once(head, once)
                following = join((entry, head, self.state, *loop.continues))
                assert following is not None
                if number:
                    following = {n: replace(s, views=_widened(head[n].views, s.views)) if n in head else s for n, s in following.items()}
                if following == head:
                    break
                head = following
        loop = self.run_once(head, once)
        self.state = head
        self.state = join((exhausted(), *loop.breaks))

    def run_once(self, head: State, once: Callable[[], None]) -> _Loop:
        loop = _Loop()
        self.state = head
        self.loops.append(loop)
        once()
        self.loops.pop()
        return loop

    def loop_body(self, ghost: ir.Ghost | None, body: ir.Block) -> None:
        if ghost is not None:
            self.ghost(ghost)
        self.block(body)

    # --- match and try ------------------------------------------------------------------------------------

    def match(self, stmt: ir.Match) -> None:
        self.activate((stmt.subject,), stmt.span)
        source: tuple[ir.Place, ...] = ()
        if isinstance(stmt.subject, ir.Use) and stmt.subject.mode != "copy":
            source = tuple(_forget_indices(p) for p in self.resolve(stmt.subject.place))
        before = self.state
        exits: list[State | None] = []
        for case in stmt.cases:
            self.state = before
            self.bind_pattern(case.pattern, source, stmt.span)
            self.block(case.test)
            if case.guard is not None:
                self.activate((case.guard,), stmt.span)
                before = join((before, self.state))
            self.block(case.body)
            exits.append(self.state)
        self.state = join(exits)

    def bind_pattern(self, pattern: ir.Pattern, source: tuple[ir.Place, ...], span: Span) -> None:
        match pattern:
            case ir.BindPattern(target, inner):
                self.bind_target(target, source or None, span)
                self.bind_pattern(inner, source, span)
            case ir.TuplePattern(parts):
                for index, part in enumerate(parts):
                    self.bind_pattern(part, tuple(p.then(ir.Item(index)) for p in source), span)
            case ir.ClassPattern(_, fields, whole):
                self.bind_pattern(whole, source, span)
                for name, part in fields:
                    self.bind_pattern(part, tuple(p.then(ir.Field(name)) for p in source), span)
            case _:
                pass

    def try_statement(self, stmt: ir.Try) -> None:
        jumps = [(loop.breaks, len(loop.breaks)) for loop in self.loops] \
            + [(loop.continues, len(loop.continues)) for loop in self.loops]
        leaving: list[State] = []               # every state in which `finally` can start
        inside: list[State] = [self.current()]
        with self.sink(inside):
            self.block(stmt.body)
        normal = self.state
        exits: list[State | None] = []
        with self.sink(leaving):
            if normal is not None:
                self.block(stmt.orelse)
            exits.append(self.state)
            for handler in stmt.handlers:
                self.state = join(inside)
                self.block(handler.body)
                exits.append(self.state)
        leaving += inside
        self.state = join(exits)
        if not stmt.final:
            self.sinks[-1].extend(leaving)
            return
        after = self.state
        self.state = join((after, *leaving))
        self.block(stmt.final)
        if self.state is not None:
            self.sinks[-1].append(self.state)
        with self.quiet():
            for states, start in jumps:
                states[start:] = [s for s in (self.through(stmt.final, state) for state in states[start:]) if s is not None]
            self.state = None if after is None else self.through(stmt.final, after)

    @contextmanager
    def sink(self, states: list[State]) -> Generator[None]:
        self.sinks.append(states)
        try:
            yield
        finally:
            self.sinks.pop()

    def through(self, body: ir.Block, state: State) -> State | None:
        self.state = state
        self.block(body)
        return self.state

    # --- specifications -------------------------------------------------------------------------------------

    def ghost(self, stmt: ir.Ghost) -> None:
        """A specification may read a value that is still there. `old(...)` refers to the entry of the function."""
        names = dict(stmt.names)

        def visit(node: ast.AST) -> None:
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id.removeprefix("%") == "old":
                return
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load) and self.tracked(names.get(node.id, "")):
                self.read(ir.Place(names[node.id]), self.src.span(node))
            for child in ast.iter_child_nodes(node):
                visit(child)

        for statement in stmt.statements:
            visit(statement)


def _outside(name: str) -> Status:
    """A value that belongs to the caller of the function or lambda."""
    return Status(None, frozenset({ir.Place(f"@{name}")}))


def _shown(name: str) -> str:
    return "this value" if name.startswith("%") else f"`{name.split('%')[0]}`"


def _forget_indices(place: ir.Place) -> ir.Place:
    """The place without indices that depend on variables, whose values can change later."""
    return replace(place, path=tuple(ir.At(None) if isinstance(p, ir.At) and not isinstance(p.index, ir.Const) else p
                                     for p in place.path))


def _can_raise(value: ir.Value) -> bool:
    match value:
        case ir.Call(asserts=asserts) | ir.Each(asserts=asserts):
            return not asserts
        case ir.Gather(children):
            return any(_can_raise(child.call) for child in children)
        case _:
            return False
