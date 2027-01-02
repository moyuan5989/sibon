"""Agreement of the value semantics with CPython.

    python conformance/fuzz_values.py [--generate KIND] [--seed N] [--seconds N] [--programs N] [--without CODE]

Mutants of the seed programs, or generated programs about ownership (programs.py), names (names.py) or
control flow (flow.py), that pass every stage of `sibon check` are lowered to BIR and interpreted with immutable
values (sibon/tool/bir/model.py). CPython must give the same result or exception and the same final
arguments, and no mutable object may be reachable twice from them. Calls that break an obligation of the
verifier are skipped. `--without` ignores a rule of the borrow stage, which should produce failures.
"""
# mypy: disable-error-code="redundant-cast"
from __future__ import annotations

import dataclasses
import enum
import random
import signal
import zlib
from collections import Counter, deque
from collections.abc import Callable, Collection, Iterable, Iterator, Mapping, Sequence
from copy import deepcopy
from dataclasses import dataclass
from types import ModuleType
from typing import Any, cast

from fuzz_types import CALL_SECONDS, Report, TooSlow, arguments, call_functions, fuzz, generate, mutants, new_object, report, seeds
import flow
import names
import programs
import views

from sibon.tool.bir.borrow import check_borrows
from sibon.tool.bir.ir import FunctionBody
from sibon.tool.bir.lower import lower_module
from sibon.tool.bir.model import (
    DictValue, FunctionValue, Interpreter, ListValue, OutOfFuel, Raised, RecordValue, SetValue, Value, Violated,
)
from sibon.tool.source import SourceFile
from sibon.tool.stages import readers
from sibon.tool.surface.subset import check_source
from sibon.tool.types.check import check_types
from sibon.tool.types.symbols import Function, Module
from sibon.tool.types.ty import Fn, Member

GENERATORS = {"ownership": programs.program, "names": names.program, "flow": flow.program, "views": views.program}
FUEL = 5_000
ABORTS = (TooSlow, RecursionError, MemoryError, OverflowError)


@dataclass(frozen=True, slots=True)
class Program:
    module: Module
    bodies: Mapping[str, FunctionBody]
    disjoint: bool                      # whether overlapping arguments are an obligation
    parts: Collection[str]              # functions that are only run as a part of their callers


def accept(text: str, without: frozenset[str] = frozenset()) -> Program | None:
    src = SourceFile("mutant.py", text)
    if check_source(src):
        return None
    typed = check_types(src)
    if typed.diagnostics:
        return None
    bodies = lower_module(src, typed)
    read = [body for name, body in bodies.items() if name not in typed.replaced]
    if any(d.code not in without for d in check_borrows(src, read, readers(src, typed))[0]):
        return None
    return Program(typed.module, bodies, "S503" not in without, typed.replaced.keys())


# --- values ---------------------------------------------------------------------------------------

def to_value(value: Any, module: Module) -> Value:
    """The meaning of a CPython object."""
    def each(items: Iterable[Any]) -> tuple[Value, ...]:
        return tuple(to_value(v, module) for v in items)

    if value is None or isinstance(value, (int, str)):
        return value
    if isinstance(value, enum.Enum):
        return module.enums[type(value).__name__].members[value.name]
    if isinstance(value, (set, frozenset)):
        return SetValue(frozenset(each(cast(Iterable[Any], value))), "set" if isinstance(value, set) else "frozenset")
    if isinstance(value, tuple):
        return each(cast(tuple[Any, ...], value))
    if isinstance(value, (list, deque)):
        return ListValue(each(cast(list[Any], value)))
    if isinstance(value, dict):
        entries = cast(dict[Any, Any], value)
        return DictValue(dict(zip(each(entries), each(entries.values()), strict=True)))
    name = type(value).__name__
    fields = (module.exceptions[name].fields or () if isinstance(value, Exception) and name in module.exceptions
              else module.records[name].fields if name in module.records else ())
    return RecordValue(name, tuple((f.name, to_value(getattr(value, f.name), module)) for f in fields))


def exact(value: Value) -> object:
    """Distinguishes everything that a program can: `True` from `1`, and the order of a dictionary."""
    match value:
        case ListValue(items):
            return "list", [exact(v) for v in items]
        case DictValue(entries):
            return "dict", [(exact(k), exact(v)) for k, v in entries.items()]
        case SetValue(members, kind):
            return kind, sorted((exact(v) for v in members), key=repr)
        case RecordValue(name, fields):
            return name, [(f, exact(v)) for f, v in fields]
        case tuple():
            return "tuple", [exact(v) for v in value]
        case _:
            return type(value).__name__, value


def mutable_objects(value: Any) -> Iterator[int]:
    """The identities of the lists and dictionaries in `value`, with repetitions."""
    parts: Iterable[Any] = ()
    if isinstance(value, (list, deque, dict, set)):
        yield id(cast(object, value))
        value = cast(Any, value)
    if isinstance(value, (list, deque, tuple)):
        parts = cast(Sequence[Any], value)
    elif isinstance(value, dict):
        parts = cast(dict[Any, Any], value).values()
    elif dataclasses.is_dataclass(value):
        parts = [getattr(value, f.name) for f in dataclasses.fields(value)]
    elif type(value).__init__ is not object.__init__ and hasattr(value, "__dict__") and not isinstance(value, Exception | enum.Enum):
        yield id(value)
        parts = cast(dict[str, Any], value.__dict__).values()
    for part in parts:
        yield from mutable_objects(part)


def function_argument(ty: Fn, rng: random.Random, module: Module, namespace: ModuleType) -> Callable[..., Any]:
    """A function that picks one of a few results by the value of its arguments."""
    results = [generate(ty.result, rng, module, namespace) for _ in range(3)]

    def call(*args: Any) -> Any:
        key = repr([exact(to_value(a, module)) for a in args])
        return deepcopy(results[zlib.crc32(key.encode()) % len(results)])
    return call


def from_value(value: Value, namespace: ModuleType) -> Any:
    match value:
        case ListValue(items):
            return [from_value(v, namespace) for v in items]
        case DictValue(entries):
            return {from_value(k, namespace): from_value(v, namespace) for k, v in entries.items()}
        case SetValue(members, kind):
            found = [from_value(v, namespace) for v in members]
            return set(found) if kind == "set" else frozenset(found)
        case Member(choice, name):
            return getattr(namespace, choice)[name]
        case RecordValue(name, fields):
            return new_object(getattr(namespace, name), {f: from_value(v, namespace) for f, v in fields})
        case tuple():
            return tuple(from_value(v, namespace) for v in value)
        case _:
            return value


# --- running --------------------------------------------------------------------------------------

def run(text: str, program: Program, rng: random.Random) -> Report:
    return call_functions(text, program.module, lambda fn, namespace: None if fn.name in program.parts else compare(fn, program, namespace, rng))


def _limited[T](work: Callable[[], T]) -> T:
    signal.setitimer(signal.ITIMER_REAL, CALL_SECONDS)
    try:
        return work()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def compare(fn: Function, program: Program, namespace: ModuleType, rng: random.Random) -> str | None:
    module = program.module

    def modelled(call: Callable[..., Any]) -> FunctionValue:
        return FunctionValue(lambda *args: to_value(call(*(from_value(a, namespace) for a in args)), module))

    args = [function_argument(p.ty, rng, module, namespace) if isinstance(p.ty, Fn)
            else generate(p.ty, rng, module, namespace) for p in fn.params]
    before = [modelled(a) if callable(a) else to_value(a, module) for a in args]
    model = Interpreter(module, program.bodies, FUEL, program.disjoint)
    model.constants = {n: to_value(getattr(namespace, n), module) for n in module.constants}
    shown = f"{fn.name}({', '.join(map(repr, args))})"
    try:
        wanted, wanted_finals = _limited(lambda: model.run(fn.name, before))
    except (Violated, OutOfFuel, *ABORTS):
        return None

    found: Any = None
    error: Exception | None = None
    function = getattr(namespace, fn.origin or fn.name)
    positional = [a for p, a in zip(fn.params, args, strict=True) if not p.keyword_only]
    keywords = {p.name: a for p, a in zip(fn.params, args, strict=True) if p.keyword_only}
    try:
        found = _limited(lambda: function(*positional, **keywords))
    except ABORTS:
        return None
    except Exception as exc:
        error = exc

    if error is not None or isinstance(wanted, Raised):
        got = to_value(error, module) if error is not None else None
        expected = wanted.error if isinstance(wanted, Raised) else None
        if exact(got) != exact(expected):
            return f"{shown}: CPython raised {error!r}, the model {expected!r}, returned {found!r} and {wanted!r}"
    elif exact(to_value(found, module)) != exact(wanted):
        return f"{shown}: CPython returned {found!r}, the model {wanted!r}"

    finals = iter(wanted_finals)
    kept: list[Any] = [found]
    for param, arg, initial in zip(fn.params, args, before, strict=True):
        if callable(arg) or param.mode == "own":
            continue
        kept.append(arg)
        final = next(finals) if param.mode == "mut" else initial
        if exact(to_value(arg, module)) != exact(final):
            return f"{shown}: CPython left {arg!r} in {param.name}, the model {final!r}"
    if any(n > 1 for n in Counter(i for v in kept for i in mutable_objects(v)).values()):
        return f"{shown}: the result {found!r} and the arguments share a mutable object"
    return None


def main() -> int:
    parser = arguments("Compare the value semantics of BIR with CPython.")
    parser.add_argument("--generate", choices=GENERATORS, help="generated programs instead of mutants")
    parser.add_argument("--without", action="append", default=[], help="ignore a rule of the borrow stage")
    args = parser.parse_args()
    without = frozenset(cast(list[str], args.without))
    produce = GENERATORS[args.generate] if args.generate else mutants([t for t in seeds() if accept(t) is not None])
    return report(*fuzz(produce, lambda text: accept(text, without), run, args.seed, args.seconds, args.programs))


if __name__ == "__main__":
    raise SystemExit(main())
