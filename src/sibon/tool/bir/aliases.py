"""Changes through the local name of a part.

    rows = self.rooms[room]
    rows.append(booking)            # self.rooms[room].append(booking), and then `rows` is read again

A name for a part of an object is a view of it: a value of its own that is read from a place. Here a change through such a
name becomes a change of that place. Afterwards every name for a part of the same object is read again, since in CPython all
of them refer to the objects that were changed. Which of the names still do that is for the borrow checker to say: `grid.pop()`
leaves `row = grid[0]` with an element that `grid` no longer has.

The variable of a loop stands for the element of the round in the same way: `for item in order.items: item.paid = True`.

The place of a name is known where one assignment reaches all its uses. Where several meet, the name can only be read.
"""
from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping
from dataclasses import replace

from sibon.tool.bir import ir
from sibon.tool.source import Span

type Aliases = dict[str, ir.Place]


def follow(fn: ir.FunctionBody) -> ir.FunctionBody:
    changed = {*_changed(fn.body)}
    parts = [*_parts(fn.body)]
    while more := {of for name, of in parts if name in changed} - changed:      # `tags = item.tags` changes `item` too
        changed |= more
    shared = {p.name for p in fn.params if p.mutable and p.mode != "own"} - _assigned(fn.body)
    return replace(fn, body=_Aliases(shared, changed).block(fn.body, {})) if changed else fn


class _Aliases:
    def __init__(self, shared: set[str], changed: set[str]) -> None:
        self.shared = shared                                        # parameters that other names can refer to as a whole
        self.changed = changed                                      # names through which something is changed
        self.counter = 0

    def block(self, body: ir.Block, known: Aliases) -> ir.Block:
        """The block with the changes made at their places. `known` is what the names stand for, here and then after it."""
        found: list[ir.Statement] = []
        for stmt in body:
            found += self.statement(stmt, known)
        return tuple(found)

    def statement(self, stmt: ir.Statement, known: Aliases) -> Iterator[ir.Statement]:
        match stmt:
            case ir.Let(target, value):
                places = [a.place for a in _changes(value)]
                yield from self.reached(places, known, stmt)
                places = [_followed(p, known) for p in places]
                value = _redirected(value, known)
                part = self.part(value, known) if target is not None else None
                if target in self.changed and part is not None:
                    before, part = self.fixed(part, stmt.span)
                    yield from before
                yield replace(stmt, value=value)
                if target is not None:
                    _forget(known, {target})
                    if part is not None:
                        known[target] = part
                yield from self.again(places, known, stmt)
            case ir.Unpack(targets, arg):
                part = self.part(ir.Load(arg), known)
                yield stmt
                _forget(known, _bound(targets))
                if part is not None and part.path:
                    known.update(_components(targets, part))
            case ir.Store(place):
                yield from self.reached([place], known, stmt)
                yield replace(stmt, place=_followed(place, known))
                yield from self.again([_followed(place, known)], known, stmt)
            case ir.Swap(first, second):
                yield from self.reached([first, second], known, stmt)
                places = [_followed(first, known), _followed(second, known)]
                yield ir.Swap(places[0], places[1], stmt.span)
                yield from self.again(places, known, stmt)
            case ir.If(_, then, orelse):
                made = replace(stmt, then=self.block(then, {**known}), orelse=self.block(orelse, {**known}))
                _forget(known, _assigned((stmt,)))
                yield made
            case ir.Match(_, cases):
                branches: list[ir.Case] = []
                for case in cases:
                    inner = {**known}
                    _forget(inner, _captured(case.pattern))
                    test = self.block(case.test, inner)
                    branches.append(replace(case, test=test, body=self.block(case.body, inner)))
                _forget(known, _assigned((stmt,)))
                yield replace(stmt, cases=tuple(branches))
            case ir.Try(body, handlers, orelse, final):
                _forget(after := {**known}, _assigned((stmt,)))
                _forget(failed := {**known}, _assigned(body))
                inner = {**known}
                body = self.block(body, inner)
                orelse = self.block(orelse, inner)
                caught = tuple(replace(h, body=self.block(h.body, _without(failed, {h.name}))) for h in handlers)
                final = self.block(final, {**after})
                _forget(known, _assigned((stmt,)))
                yield ir.Try(body, caught, orelse, final, stmt.span)
            case ir.While(test, _, _, body):
                _forget(known, _assigned((stmt,)))
                inner = {**known}
                test = self.block(test, inner)
                loop = replace(stmt, test=test, body=self.block(body, inner))
                yield from _entered(loop, known)
                yield replace(loop, views=_read_again(loop, known))
            case ir.For(target, source, _, body, span):
                found = _element(target, source)
                element = None
                if found is not None and found[0] in self.changed:
                    before, of = self.fixed(_followed(found[1], known), span)
                    yield from before
                    element = ir.Element(found[0], of, self.fresh())
                _forget(known, _assigned((stmt,)))
                inner = {**known} if element is None else {**known, element.name: element.place}
                rounds = replace(stmt, body=self.block(body, inner), element=element)
                yield from _entered(rounds, known)
                yield replace(rounds, views=_read_again(rounds, known))
            case _:
                yield stmt

    def part(self, value: ir.Value, known: Aliases) -> ir.Place | None:
        """The place of an owner that a name refers to after it gets this value, if it is not the owner of the value."""
        if not isinstance(value, ir.Load) or not isinstance(value.arg, ir.Use) or value.arg.mode not in ("ro", "take"):
            return None
        place = _followed(value.arg.place, known)
        return place if place.path or place.root in self.shared or place != value.arg.place else None

    def fresh(self) -> str:
        self.counter += 1
        return f"%at{self.counter}"

    def fixed(self, place: ir.Place, span: Span) -> tuple[list[ir.Statement], ir.Place]:
        """The same place for as long as the name is used: `k` can change after `rows = d[k]`."""
        before: list[ir.Statement] = []
        path: list[ir.Projection] = []
        for step in place.path:
            if isinstance(step, ir.At) and isinstance(step.index, ir.Use) and not step.index.place.root.startswith("%"):
                name = self.fresh()
                before.append(ir.Let(name, ir.Load(step.index), span, step.index.ty))
                step = ir.At(replace(step.index, place=ir.Place(name)))
            path.append(step)
        return before, ir.Place(place.root, tuple(path))

    @staticmethod
    def reached(places: Iterable[ir.Place], known: Aliases, stmt: ir.Let | ir.Store | ir.Swap) -> Iterator[ir.Statement]:
        for name in dict.fromkeys(p.root for p in places if p.root in known):
            yield ir.Reached(name, known[name], stmt.span)

    @staticmethod
    def again(places: Iterable[ir.Place], known: Aliases, stmt: ir.Let | ir.Store | ir.Swap) -> Iterator[ir.Statement]:
        roots = {p.root for p in places}
        for name, place in known.items():
            if place.root in roots and not name.startswith("%"):
                yield ir.Again(name, place, stmt.span)


def _element(target: ir.Target, source: ir.Iterator) -> tuple[str, ir.Place] | None:
    """The variable of a loop that refers to an element, and the place of the collection."""
    match target, source:
        case ir.Bind(name, True), ir.Elements(ir.Use(place, "ro" | "take"), "elements" | "values"):
            return name, place
        case (_, ir.Bind(name, True)), ir.Elements(ir.Use(place, "ro" | "take"), "items"):
            return name, place
        case (_, inner), ir.Enumerate(elements):
            return _element(inner, elements)
        case _:
            return None


def _followed(place: ir.Place, known: Mapping[str, ir.Place]) -> ir.Place:
    return known[place.root].then(*place.path) if place.root in known else place


def _redirected(value: ir.Value, known: Aliases) -> ir.Value:
    """The value, where what changes through a name changes at the place of the name."""
    def moved(arg: ir.Arg) -> ir.Arg:
        return replace(arg, place=_followed(arg.place, known)) if isinstance(arg, ir.Use) and arg.mode == "mut" else arg

    match value:
        case ir.Op(args=args) | ir.Call(args=args):
            return replace(value, args=tuple(map(moved, args)))
        case ir.Gather(children):
            calls: list[ir.Child] = []
            for child in children:
                call = _redirected(child.call, known)
                assert isinstance(call, (ir.Call, ir.Each, ir.Gather))
                calls.append(replace(child, call=call))
            return ir.Gather(tuple(calls))
        case _:
            return value


def _changes(value: ir.Value) -> Iterator[ir.Use]:
    match value:
        case ir.Op(args=args) | ir.Call(args=args):
            yield from (a for a in args if isinstance(a, ir.Use) and a.mode == "mut")
        case ir.Gather(children):
            for child in children:
                yield from _changes(child.call)
        case _:
            pass


def _inside(stmt: ir.Statement) -> Iterator[ir.Block]:
    match stmt:
        case ir.If(_, then, orelse):
            yield from (then, orelse)
        case ir.While(test, _, _, body):
            yield from (test, body)
        case ir.For(body=body):
            yield body
        case ir.Match(_, cases):
            for case in cases:
                yield from (case.test, case.body)
        case ir.Try(body, handlers, orelse, final):
            yield from (body, orelse, final, *(h.body for h in handlers))
        case _:
            pass


def _changed(body: ir.Block) -> Iterator[str]:
    """The names through which a block changes something."""
    for stmt in body:
        match stmt:
            case ir.Let(_, value):
                yield from (a.place.root for a in _changes(value))
            case ir.Store(place):
                yield place.root
            case ir.Swap(first, second):
                yield from (first.root, second.root)
            case _:
                for block in _inside(stmt):
                    yield from _changed(block)


def _parts(body: ir.Block) -> Iterator[tuple[str, str]]:
    """Names that may refer to a part of what another name refers to."""
    for stmt in body:
        match stmt:
            case ir.Let(str() as target, ir.Load(ir.Use(place))):
                yield target, place.root
            case ir.Unpack(targets, ir.Use(place)):
                yield from ((name, place.root) for name in _bound(targets))
            case ir.For(target, source) if (found := _element(target, source)) is not None:
                yield found[0], found[1].root
            case _:
                pass
        for block in _inside(stmt):
            yield from _parts(block)


def _assigned(body: ir.Block) -> set[str]:
    """The names that a block gives another value."""
    found: set[str] = set()
    for stmt in body:
        match stmt:
            case ir.Let(target) if target is not None:
                found.add(target)
            case ir.Unpack(targets):
                found |= _bound(targets)
            case ir.For(target):
                found |= _bound(target)
            case ir.Match(_, cases):
                found.update(*(_captured(c.pattern) for c in cases))
            case ir.Try(_, handlers):
                found.update(h.name for h in handlers if h.name is not None)
            case _:
                pass
        found.update(*map(_assigned, _inside(stmt)))
    return found


def _bound(target: ir.Target) -> set[str]:
    match target:
        case None:
            return set()
        case ir.Bind(name):
            return {name}
        case _:
            return {n for part in target for n in _bound(part)}


def _captured(pattern: ir.Pattern) -> set[str]:
    match pattern:
        case ir.BindPattern(target, inner):
            return {target.name} | _captured(inner)
        case ir.TuplePattern(parts) | ir.OrPattern(parts):
            return {n for p in parts for n in _captured(p)}
        case ir.ClassPattern(_, fields, whole):
            return _captured(whole) | {n for _, p in fields for n in _captured(p)}
        case _:
            return set()


def _components(target: ir.Target, place: ir.Place) -> Iterator[tuple[str, ir.Place]]:
    match target:
        case None:
            pass
        case ir.Bind(name, mutable):
            if mutable:
                yield name, place
        case _:
            for i, part in enumerate(target):
                yield from _components(part, place.then(ir.Item(i)))


def _forget(known: Aliases, names: set[str]) -> None:
    """Without the names that get another value, and without those whose place depends on one."""
    for name, place in [*known.items()]:
        indices = (s.index.place.root for s in place.path if isinstance(s, ir.At) and isinstance(s.index, ir.Use))
        if name in names or place.root in names or not names.isdisjoint(indices):
            del known[name]


def _without(known: Aliases, names: set[str] | set[str | None]) -> Aliases:
    found = {**known}
    _forget(found, {n for n in names if n is not None})
    return found


def _read_again(loop: ir.While | ir.For, known: Aliases) -> tuple[ir.Again, ...]:
    """The names from before a loop that a round of it reads again."""
    return tuple(ir.Again(n, known[n], loop.span) for n in dict.fromkeys(_named(loop, ir.Again)) if n in known)


def _entered(loop: ir.While | ir.For, known: Aliases) -> Iterator[ir.Reached]:
    """The names from before a loop through which it changes something still refer to their places when it starts."""
    names = [*_named(loop, ir.Reached)]
    if isinstance(loop, ir.For) and loop.element is not None and (found := _element(loop.target, loop.source)) is not None:
        names.append(found[1].root)
    yield from (ir.Reached(n, known[n], loop.span) for n in dict.fromkeys(names) if n in known)


def _named(loop: ir.While | ir.For, kind: type[ir.Again | ir.Reached]) -> Iterator[str]:
    def names(body: ir.Block) -> Iterator[str]:
        for stmt in body:
            if isinstance(stmt, kind):
                yield stmt.name
            for block in _inside(stmt):
                yield from names(block)

    yield from names((loop,))
