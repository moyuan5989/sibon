"""The value semantics of BIR, as an interpreter.

Values are immutable. Changing a place replaces the value of its root by an updated copy, and a call gives the
final values of its `Mut` parameters back to the caller. Nothing here can observe sharing, so agreement with
CPython on a program is evidence that the program has none.
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from heapq import heapify, heappop, heappush
from typing import Any, cast

from sibon.tool.bir import ir
from sibon.tool.surface import formats
from sibon.tool.types.symbols import Module
from sibon.tool.types.ty import Member

INDEX_LIMIT = 2**63
_SET_OPERATORS = frozenset({"or", "and", "sub", "xor", "lt", "le", "gt", "ge"})


@dataclass(frozen=True, slots=True)
class ListValue:
    items: tuple[Value, ...]


@dataclass(frozen=True, slots=True)
class SetValue:
    items: frozenset[Value]
    kind: str = "set"                       # or "frozenset"


@dataclass(frozen=True, slots=True)
class DictValue:
    entries: Mapping[Value, Value]          # never changed after construction


@dataclass(frozen=True, slots=True)
class RecordValue:
    """A record, or an exception with its fields."""
    name: str
    fields: tuple[tuple[str, Value], ...] = ()


@dataclass(frozen=True, slots=True)
class FunctionValue:
    call: Callable[..., Value]


type Value = (int | bool | str | Member | None | tuple[Value, ...] | ListValue | SetValue | DictValue | RecordValue
              | FunctionValue)


class Raised(Exception):
    """An exception of the program."""

    def __init__(self, error: RecordValue) -> None:
        self.error = error


class Violated(Exception):
    """An obligation does not hold, so the program would not be verified."""


class OutOfFuel(Exception):
    pass


class _Break(Exception):
    pass


class _Continue(Exception):
    pass


class _Return(Exception):
    def __init__(self, value: Value) -> None:
        self.value = value


type Env = dict[str, Value]


def fail(name: str) -> Raised:
    return Raised(RecordValue(name))


def items_of(value: Any) -> tuple[Value, ...]:
    return value.items if isinstance(value, ListValue) else value


def class_name(value: Value) -> str:
    match value:
        case ListValue():
            return "list"
        case DictValue():
            return "dict"
        case SetValue(_, kind):
            return kind
        case RecordValue(name):
            return name.partition("[")[0]
        case Member(name):
            return name
        case None:
            return "None"
        case _:
            return type(value).__name__


def position(index: int, length: int) -> int:
    """An index in `0..length`, counted from the end if negative."""
    if not -length <= index < length:
        raise fail("IndexError")
    return index % length


class Interpreter:
    """`disjoint`: arguments that overlap break an obligation. Otherwise each `mut` argument is written back in turn."""

    def __init__(self, module: Module, bodies: Mapping[str, ir.FunctionBody], fuel: int = 20_000,
                 disjoint: bool = True) -> None:
        self.module = module
        self.bodies = bodies
        self.fuel = fuel
        self.disjoint = disjoint
        self.handling: list[RecordValue] = []
        self.constants: dict[str, Value] = {}

    # --- functions --------------------------------------------------------------------------------------

    def run(self, name: str, args: Sequence[Value]) -> tuple[Value | Raised, tuple[Value, ...]]:
        """Call a function. Returns its result or exception, and the final values of its `Mut` parameters."""
        body = self.bodies[name]
        env: Env = {p.name: a for p, a in zip(body.params, args, strict=True)}
        result: Value | Raised = None
        try:
            self.block(body.body, env)
        except _Return as done:
            result = done.value
        except Raised as error:
            result = error
        return result, tuple(env[p.name] for p in body.params if p.mode == "mut")

    # --- places -----------------------------------------------------------------------------------------

    def index(self, projection: ir.At, env: Env) -> Any:
        assert projection.index is not None
        return self.arg(projection.index, env)

    def project(self, value: Any, projection: ir.Projection, env: Env) -> Any:
        match projection:
            case ir.Field(name) if isinstance(value, Member):
                return value.name if name == "name" else value.value
            case ir.Field(name):
                return dict(value.fields)[name]
            case ir.Item(index):
                return value[index]
            case ir.At():
                return self.element(value, self.index(projection, env))

    def element(self, value: Any, index: Any) -> Any:
        if isinstance(value, DictValue):
            if index not in value.entries:
                raise fail("KeyError")
            return value.entries[index]
        elements = value if isinstance(value, str) else items_of(value)
        return elements[position(index, len(elements))]

    def load(self, place: ir.Place, env: Env) -> Value:
        value = env[place.root]
        for projection in place.path:
            value = self.project(value, projection, env)
        return value

    def update(self, place: ir.Place, new: Value, env: Env) -> None:
        env[place.root] = self.replaced(env[place.root], place.path, new, env)

    def replaced(self, value: Any, path: tuple[ir.Projection, ...], new: Value, env: Env) -> Value:
        if not path:
            return new
        first, *rest = path
        if isinstance(first, ir.At) and isinstance(value, DictValue):
            key = self.index(first, env)
            inner = self.replaced(value.entries[key], tuple(rest), new, env) if rest else new
            return DictValue({**value.entries, key: inner})
        if isinstance(first, ir.Field):
            return RecordValue(value.name, tuple((n, self.replaced(v, tuple(rest), new, env) if n == first.name else v)
                                                 for n, v in value.fields))
        elements = items_of(value)
        where = first.index if isinstance(first, ir.Item) else position(self.index(first, env), len(elements))
        inner = self.replaced(elements[where], tuple(rest), new, env)
        updated = (*elements[:where], inner, *elements[where + 1:])
        return ListValue(updated) if isinstance(value, ListValue) else updated

    def route(self, place: ir.Place, env: Env) -> list[Any]:
        """The place with every index evaluated and normalised."""
        route: list[Any] = [place.root]
        value: Any = env[place.root]
        for projection in place.path:
            if isinstance(projection, ir.At) and not isinstance(value, DictValue):
                route.append(position(self.index(projection, env), len(items_of(value))))
            else:
                route.append(self.index(projection, env) if isinstance(projection, ir.At) else
                             projection.index if isinstance(projection, ir.Item) else projection.name)
            value = self.project(value, projection, env)
        return route

    def require_disjoint(self, args: Sequence[ir.Arg], env: Env) -> None:
        """The obligation that S503 leaves for indices with unknown values."""
        if not self.disjoint:
            return
        uses = [a for a in args if isinstance(a, ir.Use) and a.mode != "copy"]
        for i, first in enumerate(uses):
            for second in uses[i + 1:]:
                if "mut" in (first.mode, second.mode):
                    a, b = self.route(first.place, env), self.route(second.place, env)
                    if all(x == y for x, y in zip(a, b)):
                        raise Violated

    # --- operands ---------------------------------------------------------------------------------------

    def arg(self, arg: ir.Arg, env: Env) -> Value:
        match arg:
            case ir.Const(value):
                return value
            case ir.Global(name):
                return self.constants[name]
            case ir.Use(place):
                return self.load(place, env)
            case ir.FunctionRef(name):
                if name in self.bodies:
                    return FunctionValue(lambda *args: self.pure_call(name, args))
                return FunctionValue(lambda *args: self.operation(name, list(args), {}))
            case ir.BoundMethod(receiver, method):
                bound = self.arg(receiver, env)
                if method in self.bodies:
                    return FunctionValue(lambda *args: self.pure_call(method, (bound, *args)))
                return FunctionValue(lambda *args: self.operation(method, [bound, *args], {}))
            case ir.Closure():
                return FunctionValue(lambda *args: self.closure(arg, env, args))
            case ir.Iterate(source):
                return tuple(self.iterate(source, env))

    def pure_call(self, name: str, args: Sequence[Value]) -> Value:
        result, _ = self.run(name, args)
        if isinstance(result, Raised):
            raise Violated
        return result

    def closure(self, closure: ir.Closure, env: Env, args: Sequence[Value]) -> Value:
        inner = {**env, **dict(zip(closure.params, args, strict=True))}
        try:
            self.block(closure.body, inner)
            return self.arg(closure.result, inner)
        except Raised as error:
            raise Violated from error

    def iterate(self, source: ir.Iterator, env: Env) -> Sequence[Value]:
        match source:
            case ir.Elements(of, what):
                value: Any = self.arg(of, env)
                if isinstance(value, DictValue):
                    return list(value.entries) if what == "keys" else list(value.entries.values()) if what == "values" \
                        else list(value.entries.items())
                return self.sequence(value)
            case ir.Range(args):
                bounds: list[Any] = [self.arg(a, env) for a in args]
                found = range(*bounds)
                if (found.stop - found.start) // found.step > self.fuel:
                    raise OutOfFuel
                return found
            case ir.Enumerate(inner, start):
                values = self.iterate(inner, env)
                first: Any = self.arg(start, env)
                return [(first + i, v) for i, v in enumerate(values)]
            case ir.Zip(sources):
                columns = [self.iterate(s, env) for s in sources]
                if len({len(c) for c in columns}) > 1:
                    raise Violated
                return list(zip(*columns, strict=True))
            case ir.Reversed(inner):
                return self.iterate(inner, env)[::-1]
            case ir.Everything():
                raise OutOfFuel

    def bind(self, target: ir.Target, value: Any, env: Env) -> None:
        match target:
            case None:
                pass
            case ir.Bind(name):
                env[name] = value
            case _:
                for part, item in zip(target, value, strict=True):
                    self.bind(part, item, env)

    # --- right-hand sides -------------------------------------------------------------------------------

    def value(self, value: ir.Value, env: Env) -> Any:
        self.fuel -= 1
        if self.fuel < 0:
            raise OutOfFuel
        match value:
            case ir.Load(arg):
                return self.arg(arg, env)
            case ir.Op():
                try:
                    return self.builtin(value, env)
                except Raised:
                    if value.asserts:
                        raise Violated from None
                    raise
            case ir.Call(function, args, asserts):
                return self.call(function, args, asserts, env)
            case ir.Each() | ir.Gather():
                raise OutOfFuel                                 # replay runs these programs in CPython
            case ir.CallValue(name, args):
                callee: Any = env[name]
                return callee.call(*(self.arg(a, env) for a in args))
            case ir.Build(kind, args):
                return self.build(kind, [self.arg(a, env) for a in args])
            case ir.Comprehension():
                out: list[tuple[Value, ...]] = []
                self.comprehension(value, 0, dict(env), out)
                if value.kind == "list":
                    return ListValue(tuple(v for (v,) in out))
                return DictValue({k: v for k, v in out})
            case ir.Old():
                raise AssertionError("specifications do not run")

    def comprehension(self, value: ir.Comprehension, depth: int, env: Env, out: list[tuple[Value, ...]]) -> None:
        if depth == len(value.clauses):
            self.block(value.body, env)
            out.append(tuple(self.arg(p, env) for p in value.parts))
            return
        clause = value.clauses[depth]
        self.block(clause.before, env)
        for item in self.iterate(clause.source, env):
            self.fuel -= 1
            if self.fuel < 0:
                raise OutOfFuel
            self.bind(clause.target, item, env)
            if self.all_hold(clause.conditions, env):
                self.comprehension(value, depth + 1, env, out)

    def all_hold(self, conditions: Iterable[tuple[ir.Block, ir.Arg]], env: Env) -> bool:
        for before, condition in conditions:
            self.block(before, env)
            if not self.arg(condition, env):
                return False
        return True

    def build(self, kind: str, args: list[Value]) -> Value:
        if kind == "tuple":
            return tuple(args)
        if kind == "list":
            return ListValue(tuple(args))
        if kind == "set":
            return SetValue(frozenset(args))
        if kind == "dict":
            return DictValue(dict(zip(args[::2], args[1::2], strict=True)))
        fields = self.module.records[kind].fields
        return RecordValue(kind, tuple((f.name, a) for f, a in zip(fields, args, strict=True)))

    def call(self, function: str, args: Sequence[ir.Arg], asserts: bool, env: Env) -> Value:
        self.require_disjoint(args, env)
        result, finals = self.run(function, [self.arg(a, env) for a in args])
        changed = [a for a in args if isinstance(a, ir.Use) and a.mode == "mut"]
        for use, final in zip(changed, finals, strict=True):
            self.update(use.place, final, env)
        if isinstance(result, Raised):
            if asserts:
                raise Violated
            raise result
        return result

    def builtin(self, op: ir.Op, env: Env) -> Any:
        self.require_disjoint(op.args, env)
        values = [self.arg(a, env) for a in op.args]
        if op.name == "isinstance":
            return class_name(values[0]) in op.names
        count = len(values) - len(op.names)
        keywords = dict(zip(op.names, values[count:], strict=True))
        first = op.args[0] if op.args else None
        if isinstance(first, ir.Use) and first.mode == "mut":
            result, new = self.procedure(op.name, values[0], values[1:count], keywords)
            self.update(first.place, new, env)
            return result
        return self.operation(op.name, values[:count], keywords)

    # --- operations ---------------------------------------------------------------------------------------

    def procedure(self, name: str, target: Any, args: list[Any], keywords: dict[str, Any]) -> tuple[Value, Value]:
        """An operation that changes its first argument. Returns its result and the new value."""
        if isinstance(target, DictValue):
            entries = dict(target.entries)
            result: Value = None
            match name:
                case "dict.pop":
                    if args[0] in entries:
                        result = entries.pop(args[0])
                    elif len(args) == 2:
                        result = args[1]
                    else:
                        raise fail("KeyError")
                case "dict.__delitem__":
                    if args[0] not in entries:
                        raise fail("KeyError")
                    del entries[args[0]]
                case "dict.setdefault":
                    result = entries.setdefault(args[0], args[1])
                case "dict.update" | "ior":
                    entries.update(args[0].entries)
                case "dict.clear":
                    entries = {}
                case _:
                    raise NotImplementedError(name)
            return result, DictValue(entries)
        if isinstance(target, SetValue):
            return None, SetValue(self.changed_set(name, target.items, args), target.kind)
        xs: tuple[Value, ...] = target.items
        match name:
            case "list.append":
                return None, ListValue((*xs, args[0]))
            case "list.extend" | "iadd":
                return None, ListValue(xs + tuple(self.sequence(args[0])))
            case "list.insert":
                self.require(-INDEX_LIMIT <= args[0] < INDEX_LIMIT)
                where = min(max(args[0] + len(xs) if args[0] < 0 else args[0], 0), len(xs))
                return None, ListValue((*xs[:where], args[1], *xs[where:]))
            case "list.pop":
                self.require(not args or -INDEX_LIMIT <= args[0] < INDEX_LIMIT)
                where = position(args[0] if args else -1, len(xs))
                return xs[where], ListValue(xs[:where] + xs[where + 1:])
            case "list.__delitem__":
                self.require(-INDEX_LIMIT <= args[0] < INDEX_LIMIT)
                where = position(args[0], len(xs))
                return None, ListValue(xs[:where] + xs[where + 1:])
            case "list.remove":
                where = self.find(xs, args[0])
                return None, ListValue(xs[:where] + xs[where + 1:])
            case "list.clear":
                return None, ListValue(())
            case "list.reverse":
                return None, ListValue(xs[::-1])
            case "list.sort":
                return None, ListValue(self.sort(xs, keywords))
            case "list.%cut":
                items = [*xs]
                del items[args[0]:args[1]]
                return None, ListValue(tuple(items))
            case "list.%paste":
                items = [*xs]
                items[args[1]:args[2]] = self.sequence(args[0])
                return None, ListValue(tuple(items))
            case "list.%insort_left" | "list.%insort_right":
                where = (bisect_left if name == "list.%insort_left" else bisect_right)(cast(Sequence[Any], xs), args[0])
                return None, ListValue((*xs[:where], args[0], *xs[where:]))
            case "list.%heappush" | "list.%heappop" | "list.%heapify":
                heap: list[Any] = [*xs]
                taken = None
                if name == "list.%heappush":
                    heappush(heap, args[0])
                elif name == "list.%heapify":
                    heapify(heap)
                elif heap:
                    taken = heappop(heap)
                else:
                    raise fail("IndexError")
                return taken, ListValue(tuple(heap))
            case _:
                raise NotImplementedError(name)

    def changed_set(self, name: str, items: frozenset[Value], args: list[Any]) -> frozenset[Value]:
        match name:
            case "set.add":
                return items | {args[0]}
            case "set.discard" | "set.remove":
                if name == "set.remove" and args[0] not in items:
                    raise fail("KeyError")
                return items - {args[0]}
            case "set.clear":
                return frozenset()
            case "set.update" | "ior":
                return items | self.elements(args[0])
            case "iand":
                return items & self.elements(args[0])
            case "isub":
                return items - self.elements(args[0])
            case "ixor":
                return items ^ self.elements(args[0])
            case _:
                raise NotImplementedError(name)

    def elements(self, value: Any) -> frozenset[Value]:
        return frozenset(self.sequence(value))

    def set_operation(self, name: str, a: SetValue, b: Any) -> Value:
        left, right = a.items, self.elements(b)
        match name:
            case "or" | "set.union":
                return SetValue(left | right, a.kind)
            case "and" | "set.intersection":
                return SetValue(left & right, a.kind)
            case "sub" | "set.difference":
                return SetValue(left - right, a.kind)
            case "xor" | "set.symmetric_difference":
                return SetValue(left ^ right, a.kind)
            case "le" | "set.issubset":
                return left <= right
            case "ge" | "set.issuperset":
                return left >= right
            case "lt":
                return left < right
            case "gt":
                return left > right
            case "set.isdisjoint":
                return left.isdisjoint(right)
            case _:
                raise NotImplementedError(name)

    def require(self, holds: bool) -> None:
        if not holds:
            raise Violated

    def sequence(self, value: Any) -> Sequence[Value]:
        if isinstance(value, DictValue):
            return list(value.entries)
        if isinstance(value, SetValue):
            return list(value.items)
        return value if isinstance(value, str) else items_of(value)

    def find(self, xs: Sequence[Value], wanted: Value) -> int:
        for i, x in enumerate(xs):
            if x == wanted:
                return i
        raise fail("ValueError")

    def sort(self, xs: Sequence[Value], keywords: dict[str, Any]) -> tuple[Value, ...]:
        """Insertion sort: stable, and equal elements keep their order when reversed."""
        key = keywords.get("key")
        pairs: list[tuple[Any, Value]] = [(key.call(x) if key is not None else x, x) for x in xs]
        out: list[tuple[Any, Value]] = []
        for pair in pairs:
            where = len(out)
            while where > 0 and (out[where - 1][0] < pair[0] if keywords.get("reverse") else pair[0] < out[where - 1][0]):
                where -= 1
            out.insert(where, pair)
        return tuple(x for _, x in out)

    def extremum(self, name: str, args: list[Any], keywords: dict[str, Any]) -> Any:
        xs = self.sequence(args[0]) if len(args) == 1 else args
        if len(xs) == 0:
            if "default" in keywords:
                return keywords["default"]
            raise fail("ValueError")
        key = keywords.get("key")
        best, best_key = xs[0], key.call(xs[0]) if key is not None else xs[0]
        for x in xs[1:]:
            k: Any = key.call(x) if key is not None else x
            if k < best_key if name == "min" else k > best_key:
                best, best_key = x, k
        return best

    def operation(self, name: str, args: list[Any], keywords: dict[str, Any]) -> Any:
        """An operation without effects."""
        a: Any = args[0] if args else None
        b: Any = args[1] if len(args) > 1 else None
        if name.startswith("str."):
            return self.text_method(name.removeprefix("str."), args)
        if name in _SET_OPERATORS and class_name(a) in ("set", "frozenset") or name.startswith("set.") and name != "set.copy":
            return self.set_operation(name, a, b)
        match name:
            case "add":
                if isinstance(a, ListValue):
                    return ListValue(a.items + b.items)
                return a + b
            case "sub":
                return a - b
            case "mul":
                if isinstance(a, int) and isinstance(b, int):
                    return a * b
                if isinstance(a, int):
                    a, b = b, a
                if not -INDEX_LIMIT <= b < INDEX_LIMIT or b * len(self.sequence(a)) > 1_000_000:
                    raise OutOfFuel
                return ListValue(a.items * b) if isinstance(a, ListValue) else a * b
            case "floordiv" | "mod" | "divmod":
                if b == 0:
                    raise fail("ZeroDivisionError")
                return a // b if name == "floordiv" else a % b if name == "mod" else (a // b, a % b)
            case "pow":
                self.require(b >= 0)
                return a**b
            case "or" if isinstance(a, DictValue):
                return DictValue({**a.entries, **b.entries})
            case "or":
                return a | b
            case "and":
                return a & b
            case "xor":
                return a ^ b
            case "lshift" | "rshift":
                self.require(b >= 0)
                if name == "lshift" and b > 100_000:
                    raise OutOfFuel
                return a << b if name == "lshift" else a >> b
            case "invert":
                return ~a
            case "neg":
                return -a
            case "pos":
                return +a
            case "abs":
                return abs(a)
            case "not":
                return not a
            case "eq":
                return a == b
            case "ne":
                return a != b
            case "lt":
                return a < b
            case "le":
                return a <= b
            case "gt":
                return a > b
            case "ge":
                return a >= b
            case "among":
                return any(a == x for x in args[1:])
            case "contains":
                if isinstance(b, DictValue):
                    return a in b.entries
                return a in b if isinstance(b, str) else any(a == x for x in self.sequence(b))
            case "reverse_slice":
                return ListValue(a.items[::-1]) if isinstance(a, ListValue) else a[::-1]
            case "slice":
                low, high = args[1], args[2]
                if isinstance(a, ListValue):
                    return ListValue(a.items[low:high])
                return a[low:high]
            case "index":
                return self.element(a, b)
            case "format" | "str":
                try:
                    if name == "format":
                        width = formats.width(b, isinstance(a, int))
                        if width is None or width > 1_000_000:
                            raise OutOfFuel
                        return format(a, b)
                    return str(a) if args else ""
                except ValueError:
                    raise fail("ValueError") from None
            case "concat":
                return "".join(args)
            case "len":
                return len(a.entries) if isinstance(a, DictValue) else len(self.sequence(a))
            case "min" | "max":
                return self.extremum(name, args, keywords)
            case "bisect_left":
                return bisect_left(cast(Sequence[Any], tuple(self.sequence(a))), b)
            case "bisect_right":
                return bisect_right(cast(Sequence[Any], tuple(self.sequence(a))), b)
            case "sum":
                total = b if b is not None else keywords.get("start", 0)
                for x in self.sequence(a):
                    total += x
                return total
            case "all":
                return all(self.sequence(a))
            case "any":
                return any(self.sequence(a))
            case "sorted":
                return ListValue(self.sort(self.sequence(a), keywords))
            case "list":
                return ListValue(tuple(self.sequence(a)) if args else ())
            case "tuple":
                return tuple(self.sequence(a)) if args else ()
            case "unpack":
                if len(found := tuple(self.sequence(a))) != args[1]:
                    raise fail("ValueError")
                return found
            case "set" | "frozenset":
                return SetValue(self.elements(a) if args else frozenset(), name)
            case "dict":
                if not args:
                    return DictValue({})
                pairs: Any = self.sequence(a)
                return DictValue(dict(a.entries) if isinstance(a, DictValue) else {k: v for k, v in pairs})
            case "int":
                return self.to_int(a)
            case "ord":
                self.require(len(a) == 1)
                return ord(a)
            case "chr":
                if not 0 <= a < 0x110000:
                    raise fail("ValueError")
                return chr(a)
            case "clone" | "list.copy" | "dict.copy" | "set.copy":
                return a
            case "replace":
                return RecordValue(a.name, tuple((n, keywords.get(n, v)) for n, v in a.fields))
            case "trace":
                return None
            case "range step":
                if a == 0:
                    raise fail("ValueError")
                return None
            case "list.count" | "tuple.count":
                return sum(1 for x in self.sequence(a) if x == b)
            case "list.index" | "tuple.index":
                return self.find(self.sequence(a), b)
            case "dict.get":
                return a.entries.get(b, args[2] if len(args) > 2 else None)
            case _:
                raise NotImplementedError(name)

    def to_int(self, value: Any) -> Value:
        try:
            return int(value)
        except ValueError:
            raise fail("ValueError") from None

    def text_method(self, name: str, args: list[Any]) -> Any:
        """Text is the same in both semantics, so CPython's method gives the value."""
        text: Any = args[0]
        rest = args[1:]
        match name:
            case "join":
                return text.join(rest[0] if isinstance(rest[0], tuple) else self.sequence(rest[0]))
            case "replace":
                self.require(all(-INDEX_LIMIT <= n < INDEX_LIMIT for n in rest[2:]))
            case "ljust" | "rjust" | "center" | "zfill":
                self.require(-INDEX_LIMIT <= rest[0] < INDEX_LIMIT)
                self.require(len(rest) == 1 or len(rest[1]) == 1)
                if rest[0] > 1_000_000:
                    raise OutOfFuel
            case "split" | "rsplit":
                self.require(all(-INDEX_LIMIT <= n < INDEX_LIMIT for n in rest[1:]))
            case _:
                pass
        try:
            result: Any = getattr(text, name)(*rest)
        except ValueError:
            raise fail("ValueError") from None
        return ListValue(tuple(cast(list[str], result))) if isinstance(result, list) else result

    # --- statements ---------------------------------------------------------------------------------------

    def block(self, body: ir.Block, env: Env) -> None:
        for stmt in body:
            self.statement(stmt, env)

    def statement(self, stmt: ir.Statement, env: Env) -> None:
        match stmt:
            case ir.Let(target, value):
                result = self.value(value, env)
                if target is not None:
                    env[target] = result
            case ir.Unpack(targets, arg):
                self.bind(targets, self.arg(arg, env), env)
            case ir.Probe(place, asserts):
                self.probe(place, asserts, env)
            case ir.Reached(name, place):
                assert env[name] == self.load(place, env), f"{name} is not what it stands for"
            case ir.Again(name, place):
                try:
                    env[name] = self.load(place, env)
                except Raised:
                    pass                                            # the name refers to something else, and is not used
            case ir.Store(place, arg, asserts):
                new = self.arg(arg, env)
                container = self.load(ir.Place(place.root, place.path[:-1]), env)
                if not isinstance(container, DictValue):
                    self.probe(place, asserts, env)
                self.update(place, new, env)
            case ir.Swap(first, second):
                a, b = self.load(first, env), self.load(second, env)
                self.update(first, b, env)
                self.update(second, a, env)
            case ir.If(condition, then, orelse):
                self.block(then if self.arg(condition, env) else orelse, env)
            case ir.While() | ir.For():
                self.loop(stmt, env)
            case ir.Match(subject, cases):
                self.match(self.arg(subject, env), cases, env)
            case ir.Try():
                self.try_statement(stmt, env)
            case ir.Raise(exception, args):
                if exception is None:
                    raise Raised(self.handling[-1])
                info = self.module.exceptions[exception]
                fields = tuple((f.name, self.arg(a, env)) for f, a in zip(info.fields or (), args, strict=False))
                raise Raised(RecordValue(exception, fields))
            case ir.Return(arg):
                raise _Return(self.arg(arg, env))
            case ir.Assert(condition):
                self.require(bool(self.arg(condition, env)))
            case ir.Unreachable():
                raise Violated
            case ir.Break():
                raise _Break
            case ir.Continue():
                raise _Continue
            case ir.Ghost():
                pass

    def probe(self, place: ir.Place, asserts: bool, env: Env) -> None:
        try:
            self.load(place, env)
        except Raised:
            if asserts:
                raise Violated from None
            raise

    def loop(self, stmt: ir.While | ir.For, env: Env) -> None:
        def rounds() -> Iterable[None]:
            if isinstance(stmt, ir.For):
                places = self.sequence(self.load(stmt.element.of, env)) if stmt.element is not None else ()
                for i, item in enumerate(self.iterate(stmt.source, env)):
                    self.bind(stmt.target, item, env)
                    if stmt.element is not None:
                        env[stmt.element.at] = places[i] if isinstance(self.load(stmt.element.of, env), DictValue) else i
                    yield
                return
            while True:
                self.block(stmt.test, env)
                if not self.arg(stmt.condition, env):
                    return
                yield

        for _ in rounds():
            self.fuel -= 1
            if self.fuel < 0:
                raise OutOfFuel
            try:
                self.block(stmt.body, env)
            except _Continue:
                pass
            except _Break:
                return

    def match(self, subject: Value, cases: Sequence[ir.Case], env: Env) -> None:
        for case in cases:
            bound: Env = {}
            if not self.matches(case.pattern, subject, bound):
                continue
            env.update(bound)
            self.block(case.test, env)
            if case.guard is None or self.arg(case.guard, env):
                self.block(case.body, env)
                return
        raise AssertionError("a match statement that covers every case")

    def matches(self, pattern: ir.Pattern, value: Any, bound: Env) -> bool:
        match pattern:
            case ir.AnyPattern():
                return True
            case ir.LiteralPattern(literal):
                return type(literal) is type(value) and literal == value
            case ir.TuplePattern(parts):
                if not isinstance(value, tuple):
                    return False
                items = cast(tuple[Value, ...], value)
                return len(items) == len(parts) \
                    and all(self.matches(p, v, bound) for p, v in zip(parts, items, strict=True))
            case ir.ClassPattern(name, fields, whole):
                return class_name(value) == name and self.matches(whole, value, bound) \
                    and all(self.matches(p, dict(value.fields)[f], bound) for f, p in fields)
            case ir.BindPattern(target, inner):
                bound[target.name] = value
                return self.matches(inner, value, bound)
            case ir.OrPattern(options):
                return any(self.matches(p, value, bound) for p in options)

    def try_statement(self, stmt: ir.Try, env: Env) -> None:
        try:
            try:
                self.block(stmt.body, env)
            except Raised as raised:
                handler = next((h for h in stmt.handlers if raised.error.name in h.classes), None)
                if handler is None:
                    raise
                if handler.name is not None:
                    env[handler.name] = raised.error
                self.handling.append(raised.error)
                try:
                    self.block(handler.body, env)
                finally:
                    self.handling.pop()
            else:
                self.block(stmt.orelse, env)
        except (Raised, _Return, _Break, _Continue):
            self.block(stmt.final, env)
            raise
        self.block(stmt.final, env)
