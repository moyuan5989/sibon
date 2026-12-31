"""Type soundness by mutation: programs the checker accepts must not fail with a type or name error on CPython.

    python conformance/fuzz_types.py [--seed N] [--seconds N] [--programs N]

Mutants of the seed programs that pass `sibon check` are run on random arguments of the declared types. A
TypeError, NameError or AttributeError, or a result outside the declared type, is a hole in the
typing rules. Accepted programs have no access to files, the network or the interpreter.
Each runs in a forked process with a limit on its processor time.
"""
from __future__ import annotations

import argparse
import ast
import copy
import dataclasses
import json
import os
import random
import signal
import sys
import time
import traceback
import warnings
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from functools import partial
from pathlib import Path
from types import FrameType, ModuleType
from typing import Any, cast

from sibon.tool.source import SourceFile
from sibon.tool.surface.subset import check_source
from sibon.tool.types.check import TypedModule, check_types
from sibon.tool.types.symbols import Function, Module
from sibon.tool.types.table import STR_METHODS
from sibon.tool.types.ty import (
    BOOL, INT, NONE, STR, Choice, DictOf, ListOf, MapView, Record, SeqView, SetOf, TupleFix, TupleOf, Ty, Union,
)

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = (TypeError, NameError, AttributeError)
CALL_SECONDS = 0.1
PROGRAM_SECONDS = 1.0
EDITION = "# sibon: 2027\n"


type Report = tuple[int, str | None]        # the number of calls, and the first failure


class TooSlow(BaseException):
    pass


def on_alarm(_signal: int, _frame: FrameType | None) -> None:
    raise TooSlow


# --- values ---------------------------------------------------------------------------------------

def takes_fields(cls: type) -> bool:
    return dataclasses.is_dataclass(cls) or issubclass(cls, Exception)


def new_object(cls: Any, fields: Mapping[str, Any]) -> Any:
    """An object with these fields. The `__init__` of a class that is not a data class has other parameters."""
    if takes_fields(cls):
        return cls(*fields.values())
    made: Any = object.__new__(cls)
    made.__dict__.update(fields)
    return made


def generate(ty: Ty, rng: random.Random, module: Module, namespace: ModuleType, depth: int = 0) -> Any:
    """A random run-time value of type `ty`."""
    def sub(t: Ty) -> Any:
        return generate(t, rng, module, namespace, depth + 1)

    size = rng.randrange(4 if depth < 2 else 2 if depth < 5 else 1)
    match ty:
        case TupleOf(elem):
            return tuple(sub(elem) for _ in range(size))
        case TupleFix(items):
            return tuple(sub(t) for t in items)
        case ListOf(elem):
            return [sub(elem) for _ in range(size)]
        case SeqView(elem):
            values = [sub(elem) for _ in range(size)]
            return values if rng.random() < 0.5 else tuple(values)
        case DictOf(key, value) | MapView(key, value):
            return {sub(key): sub(value) for _ in range(size)}
        case SetOf(elem):
            members = [sub(elem) for _ in range(size)]
            return frozenset(members) if ty.frozen else set(members)
        case Choice(name):
            return rng.choice([*getattr(namespace, name)])
        case Record(name):
            return new_object(getattr(namespace, name), {f.name: sub(f.ty) for f in module.records[name].fields})
        case Union(parts):
            # Deep inside a recursive type, prefer the members that end it.
            simple = [p for p in parts if not isinstance(p, Record) or len(module.records[p.name].fields) < 2]
            return sub(rng.choice(simple if depth > 2 and simple else parts))
        case _:
            if ty == INT:
                return rng.choice((0, 1, 2, 3, -1, -2, 7, 10, 100))
            if ty == BOOL:
                return rng.random() < 0.5
            if ty == STR:
                return rng.choice(("", "a", "ab", "a,b", "12", " x ", "é", "Zz", "ßİ", "e\u0301", "²", "a\r\nb"))
            if ty == NONE:
                return None
            raise NotImplementedError


def conforms(value: Any, ty: Ty, module: Module) -> bool:
    match ty:
        case TupleOf(elem) | ListOf(elem):
            return type(value) is (list if isinstance(ty, ListOf) else tuple) \
                and all(conforms(v, elem, module) for v in cast(Sequence[Any], value))
        case TupleFix(items):
            parts = cast(Sequence[Any], value) if type(value) is tuple else ()
            return len(parts) == len(items) and all(conforms(v, t, module) for v, t in zip(parts, items, strict=True))
        case DictOf(key, item):
            return type(value) is dict and all(conforms(k, key, module) and conforms(v, item, module)
                                               for k, v in cast(Mapping[Any, Any], value).items())
        case SetOf(elem):
            return type(value).__name__ == ty.name and all(conforms(v, elem, module) for v in cast(Iterable[Any], value))
        case Choice(name):
            return type(value).__name__ == name
        case Record(name):
            return type(value).__name__ == name and all(conforms(getattr(value, f.name), f.ty, module)
                                                        for f in module.records[name].fields)
        case Union(parts):
            return any(conforms(value, t, module) for t in parts)
        case _:
            wanted: dict[Ty, type] = {INT: int, BOOL: bool, STR: str, NONE: type(None)}
            return ty not in wanted or type(value) is wanted[ty]


# --- mutation -------------------------------------------------------------------------------------

_BINARY: tuple[Callable[[], ast.operator], ...] = (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.BitOr, ast.BitAnd, ast.BitXor)
_COMPARE: tuple[Callable[[], ast.cmpop], ...] = (
    ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.In, ast.NotIn)


def _expression_slots(tree: ast.AST) -> Iterator[tuple[ast.AST, str, int | None]]:
    for node in ast.walk(tree):
        for name, value in ast.iter_fields(node):
            if name in ("annotation", "returns", "decorator_list", "bases", "target", "targets"):
                continue
            if isinstance(value, ast.expr) and isinstance(getattr(value, "ctx", ast.Load()), ast.Load):
                yield node, name, None
            elif isinstance(value, list):
                for index, item in enumerate(cast(list[object], value)):
                    if isinstance(item, ast.expr) and isinstance(getattr(item, "ctx", ast.Load()), ast.Load):
                        yield node, name, index


def _blocks(tree: ast.AST) -> list[list[ast.stmt]]:
    return [value for node in ast.walk(tree) if not isinstance(node, (ast.Module, ast.ClassDef))
            for name in ("body", "orelse", "finalbody") if isinstance(value := getattr(node, name, None), list) and value]


_KEYWORDS = "start", "key", "default", "reverse", "strict", "sep", "maxsplit", "x", "y", "n"


def change_arguments(tree: ast.AST, rng: random.Random) -> None:
    """Another number of arguments, another order, or a name for one of them."""
    calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
    if not calls:
        return
    call = rng.choice(calls)
    others = [a for c in calls for a in (*c.args, *(k.value for k in c.keywords))] or [ast.Constant(1)]
    match rng.randrange(5):
        case 0:
            call.args.insert(rng.randrange(len(call.args) + 1), copy.deepcopy(rng.choice([*others, ast.Constant(0), ast.Constant(1)])))
        case 1 if call.args:
            del call.args[rng.randrange(len(call.args))]
        case 2 if call.args:
            call.keywords.append(ast.keyword(rng.choice([*_KEYWORDS, *(k.arg for c in calls for k in c.keywords if k.arg)]), call.args.pop()))
        case 3 if call.keywords:
            call.args.append(call.keywords.pop(rng.randrange(len(call.keywords))).value)
        case _:
            rng.shuffle(call.args)


def change_pattern(tree: ast.AST, rng: random.Random) -> None:
    """A pattern in the place of another one, an alternative more, or a class pattern with its fields in another order."""
    cases = [c for n in ast.walk(tree) if isinstance(n, ast.Match) for c in n.cases]
    if not cases:
        return
    case = rng.choice(cases)
    found = [p for c in cases for p in ast.walk(c.pattern) if isinstance(p, ast.pattern)]
    classes = [p for p in ast.walk(case.pattern) if isinstance(p, ast.MatchClass)]
    match rng.randrange(4):
        case 0:
            case.pattern = copy.deepcopy(rng.choice(found))
        case 1:
            case.pattern = ast.MatchOr([case.pattern, copy.deepcopy(rng.choice(found))])
        case 2 if classes:
            rng.shuffle(rng.choice(classes).patterns)
        case _:
            slots = [(p.patterns, i) for p in ast.walk(case.pattern) if isinstance(p, (ast.MatchClass, ast.MatchSequence, ast.MatchOr))
                     for i in range(len(p.patterns))]
            if slots:
                patterns, index = rng.choice(slots)
                patterns[index] = copy.deepcopy(rng.choice(found))


def mutate(tree: ast.Module, rng: random.Random) -> None:
    kind = rng.randrange(11)
    if kind >= 8:
        (change_arguments if kind < 10 else change_pattern)(tree, rng)
        return
    if kind <= 2:
        slots = list(_expression_slots(tree))
        node, name, index = rng.choice(slots)
        source, source_name, source_index = rng.choice(slots)
        value = getattr(source, source_name)
        new = copy.deepcopy(value if source_index is None else value[source_index])
        if index is None:
            setattr(node, name, new)
        else:
            getattr(node, name)[index] = new
    elif kind == 3:
        names = [n for n in ast.walk(tree) if isinstance(n, ast.Name)]
        rng.choice(names).id = rng.choice(names).id
    elif kind == 4:
        nodes = list(ast.walk(tree))
        for node in rng.sample(nodes, k=len(nodes)):
            if isinstance(node, ast.Attribute) and node.attr in STR_METHODS:
                node.attr = rng.choice(tuple(STR_METHODS))
                return
            if isinstance(node, ast.BinOp):
                node.op = rng.choice(_BINARY)()
                return
            if isinstance(node, ast.Compare):
                node.ops[rng.randrange(len(node.ops))] = rng.choice(_COMPARE)()
                return
            if isinstance(node, ast.BoolOp):
                node.op = ast.And() if isinstance(node.op, ast.Or) else ast.Or()
                return
    else:
        blocks = _blocks(tree)
        block = rng.choice(blocks)
        index = rng.randrange(len(block))
        if kind == 5 and len(block) > 1:
            del block[index]
        elif kind == 6:
            other = rng.choice(blocks)
            block.insert(index, copy.deepcopy(rng.choice(other)))
        else:
            other_index = rng.randrange(len(block))
            block[index], block[other_index] = block[other_index], block[index]


# --- running --------------------------------------------------------------------------------------

def accept(text: str) -> TypedModule | None:
    src = SourceFile("mutant.py", text)
    if check_source(src):
        return None
    typed = check_types(src)
    return None if typed.diagnostics or _outside_obligations(typed.tree) else typed


def _outside_obligations(tree: ast.Module) -> bool:
    """Programs whose failures the verifier, not the type checker, has to exclude."""
    for node in ast.walk(tree):
        if isinstance(node, ast.Pow) or (isinstance(node, ast.Name) and node.id in ("ord", "requires")):
            return True
    return False


def in_child(work: Callable[[], Report]) -> Report:
    """Run one program in a child process.

    A Python signal handler waits for the current operation, which may be building an enormous string. The
    default action of SIGPROF does not wait.
    """
    reader, writer = os.pipe()
    child = os.fork()
    if child == 0:
        status = 1
        try:
            os.close(reader)
            signal.signal(signal.SIGALRM, on_alarm)
            signal.signal(signal.SIGPROF, signal.SIG_DFL)
            signal.setitimer(signal.ITIMER_PROF, PROGRAM_SECONDS)
            sys.stdout = sys.stderr = open(os.devnull, "w")
            warnings.simplefilter("ignore")
            try:
                found = work()
            except TooSlow:                                         # the alarm came after the call, before it was turned off
                found = 0, None
            os.write(writer, json.dumps(found).encode())
            status = 0
        finally:
            os._exit(status)
    os.close(writer)
    with open(reader, encoding="utf-8") as pipe:
        report = pipe.read()
    _, status = os.waitpid(child, 0)
    if report:
        calls, problem = json.loads(report)
        return calls, problem
    if os.WIFSIGNALED(status) and os.WTERMSIG(status) == signal.SIGPROF:
        return 0, None
    return 0, f"the child process ended with status {status}"


def run(text: str, typed: TypedModule, rng: random.Random) -> Report:
    return call_functions(text, typed.module, lambda fn, namespace: _call(fn, typed.module, namespace, rng))


def call_functions(text: str, module: Module, call: Callable[[Function, ModuleType], str | None]) -> Report:
    """Call every function a few times. `call` returns a description of a failure."""
    namespace = ModuleType("mutant")
    sys.modules["mutant"] = namespace
    calls = 0
    try:
        exec(compile(text, "mutant.py", "exec"), namespace.__dict__)
        for fn in module.functions.values():
            if fn.lemma or fn.effect or not fn.supported or fn.generic:     # its instances have types to choose arguments from
                continue
            for _ in range(6):
                problem = call(fn, namespace)
                calls += 1
                if problem is not None:
                    return calls, problem
    except FORBIDDEN as exc:
        return calls, f"import: {type(exc).__name__}: {exc}"
    finally:
        del sys.modules["mutant"]
    return calls, None


def _call(fn: Function, module: Module, namespace: ModuleType, rng: random.Random) -> str | None:
    try:
        args = {p.name: generate(p.ty, rng, module, namespace) for p in fn.params}
    except NotImplementedError:
        return None
    shown = repr(args)
    signal.setitimer(signal.ITIMER_REAL, CALL_SECONDS)
    try:
        result = getattr(namespace, fn.origin or fn.name)(**args)
    except FORBIDDEN as exc:
        return f"{fn.name}({shown}) raised {type(exc).__name__}: {exc}"
    except (TooSlow, Exception, RecursionError):
        return None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    if not conforms(result, fn.result, module):
        return f"{fn.name}({shown}) returned {result!r}"[:2000]
    broken = [p.name for p in fn.params if p.mode == "mut" and not conforms(args[p.name], p.ty, module)]
    return f"{fn.name}({shown}) left {broken} outside its type: {args!r}"[:2000] if broken else None


def seeds() -> list[str]:
    paths = [*(ROOT / "conformance" / "seeds").glob("*.py"), *(ROOT / "examples").glob("*.py"),
             *(ROOT / "conformance" / "accept").glob("*.py")]
    return [p.read_text(encoding="utf-8") for p in sorted(paths)]


def mutants(texts: list[str]) -> Callable[[random.Random], str | None]:
    trees = [ast.parse(t) for t in texts]

    def produce(rng: random.Random) -> str | None:
        tree = copy.deepcopy(rng.choice(trees))
        for _ in range(rng.choice((1, 1, 2, 3))):
            mutate(tree, rng)
        try:
            text = EDITION + ast.unparse(tree)
            ast.parse(text)
        except (SyntaxError, ValueError, AttributeError, TypeError):
            return None
        return text
    return produce


def fuzz[T](
    produce: Callable[[random.Random], str | None], accept: Callable[[str], T | None],
    run: Callable[[str, T, random.Random], Report], seed: int, seconds: float, limit: int | None = None,
) -> tuple[Counter[str], list[str]]:
    """Run the programs from `produce` that the checker accepts."""
    rng = random.Random(seed)
    counts: Counter[str] = Counter()
    failures: list[str] = []
    seen: set[str] = set()
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline and (limit is None or counts["programs"] < limit):
        text = produce(rng)
        counts["programs"] += 1
        if text is None or text in seen:
            continue
        seen.add(text)
        try:
            program = accept(text)
        except Exception:
            failures.append(f"the checker failed: {traceback.format_exc()}\n{text}")
            continue
        if program is None:
            continue
        counts["accepted"] += 1
        calls, problem = in_child(partial(run, text, program, random.Random(rng.randrange(2**32))))
        counts["calls"] += calls
        if problem is not None:
            failures.append(f"{problem}\n{text}")
            if len(failures) >= 20:
                break
    return counts, failures


def arguments(description: str) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--seconds", type=float, default=30)
    parser.add_argument("--programs", type=int, help="stop after this many")
    return parser


def report(counts: Counter[str], failures: list[str]) -> int:
    for failure in failures:
        print(failure, end="\n\n")
    print(", ".join(f"{k}: {v}" for k, v in counts.items()), f"failures: {len(failures)}", sep=", ")
    return 1 if failures else 0


def main() -> int:
    args = arguments("Mutation test for the soundness of the types stage.").parse_args()
    return report(*fuzz(mutants([t for t in seeds() if accept(t) is not None]), accept, run,
                        args.seed, args.seconds, args.programs))


if __name__ == "__main__":
    raise SystemExit(main())
