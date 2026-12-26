"""The registry of L0 rules. Codes are stable: tools and agents may key on them.

Category letters follow design section 2 (P7): S soundness, C clarity, D deferred. X is for files
the checker cannot read as Adder at all, U for parts of the edition it does not implement yet.
`design` points at the section of docs/DESIGN.md that the rule comes from; `stage` is the first
checker stage that enforces it.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

type Category = Literal["S", "C", "D", "X", "U"]
type Stage = Literal["syntax", "types", "borrow"]


@dataclass(frozen=True, slots=True)
class Rule:
    code: str
    category: Category
    design: str
    title: str
    rewrite: str
    autofix: bool = False
    stage: Stage = "syntax"


_ALL: tuple[Rule, ...] = (
    # --- files ---------------------------------------------------------------------------------
    Rule("X001", "X", "4.1", "the file does not parse as Python", "fix the syntax error"),
    Rule("X002", "X", "4.1", "unknown edition", "use `# adder: 2027` as the first line"),
    Rule("X003", "X", "4.1", "the code is nested too deeply to check",
         "split the expression or the function; a long `elif` chain can be a `match` or a dictionary"),
    # --- module structure and imports (4.1) -----------------------------------------------------
    Rule("S101", "S", "4.1", "module top level runs code",
         "keep only imports, type aliases, classes, functions and immutable constants at top level"),
    Rule("S102", "S", "4.1", "import of a module outside the whitelist",
         "import only Adder modules, adder, typing, dataclasses, enum, collections.abc, annotated_types; "
         "import a library in the body of a `@trusted` function; reach the outside world through a capability parameter"),
    Rule("S103", "S", "4.1", "`import *`, a lazy import, or an import that is not at module top level",
         "import names explicitly, at the top of the module"),
    Rule("S104", "S", "4.1, 4.2", "imported name is not available",
         "use the exported vocabulary; there is no Any, cast, TypeIs, TYPE_CHECKING, NamedTuple, TypedDict, IntEnum, StrEnum or Flag"),
    Rule("S105", "S", "4.1, 4.3 O9", "dynamic feature",
         "eval, exec, getattr, setattr, globals, locals, vars, type(), id(), hash() and friends do not exist; "
         "use isinstance, match or explicit fields"),
    Rule("S106", "S", "4.1", "double-underscore name", "rename it; names starting with `__` cannot appear"),
    Rule("S107", "S", "4.7", "ambient authority",
         "use trace(...) for debugging output, or take a capability parameter", autofix=True),
    Rule("S108", "S", "4.1, 5.1", "`SPEC` used outside `if SPEC:`",
         "import SPEC from adder under its own name and use it only as `if SPEC:` without `else`"),
    Rule("S109", "S", "4.2", "a builtin name is shadowed", "choose another name"),
    Rule("S110", "S", "4.4", "`global`, `nonlocal` or `del`",
         "pass state as a Mut parameter; let a name go out of scope instead of deleting it"),
    Rule("S111", "S", "4.3 O9", "`is` compares identity", "use `==`; `is` is only for `None`", autofix=True),
    Rule("S112", "S", "4.3 O10a", "lambda outside an argument position",
         "write the lambda directly as a call argument, or use a named top-level function"),
    Rule("S113", "S", "4.3 O10", "default argument is not an immutable constant",
         "use a constant such as `()` or `None`, and create the value inside the function", autofix=True),
    Rule("S114", "S", "4.3 O8", "`[x] * n` with a mutable element shares one object n times",
         "`[x for _ in range(n)]`", autofix=True),
    Rule("S115", "S", "4.3 O12", "iterator or view object stored",
         "use enumerate, zip, reversed, .items(), .keys() and .values() directly in a for, a comprehension or a consuming call"),
    Rule("S116", "S", "4.4", "generator expression outside an allowed consumer",
         "pass it directly to all, any, sum, min, max, tuple, list, set, frozenset, sorted, str.join or gather_all; "
         "or use a list comprehension"),
    Rule("S117", "S", "4.5", "handler catches a broad or abort-class exception",
         "name the specific exception classes; MemoryError, OverflowError, RecursionError, KeyboardInterrupt, "
         "SystemExit and cancellation cannot be caught"),
    Rule("S118", "S", "4.5", "builtin exception that user code may not raise",
         "define your own exception class, or return `T | None`; only ValueError, KeyError, IndexError "
         "and ZeroDivisionError may be raised"),
    Rule("S119", "S", "4.5", "`except*`", "catch the specific exception with `except`"),
    Rule("S120", "S", "4.5", "`finally` changes control flow",
         "move the return, break, continue, raise or await after the try statement"),
    Rule("S121", "S", "4.5", "bare `raise` outside an except block", "raise a specific exception"),
    Rule("S122", "S", "4.4", "string formatting that reads attributes or depends on the version",
         "use an f-string with plain `{name}` fields of type str or int"),
    Rule("S123", "S", "5.1", "specification clause in the wrong place",
         "contracts (requires, ensures, raises, decreases, diverges) go in the `if SPEC:` block that starts the "
         "function; invariant and decreases in the block that starts a loop; proof steps come after them, or in a block of their own"),
    Rule("S124", "S", "5.5", "ghost code affects execution",
         "proof blocks may not return, break, continue, raise, await or assign executable variables"),
    Rule("S125", "S", "5.5", "ghost variable name is not fresh",
         "give the ghost variable a name not used by executable code, globals or builtins"),
    Rule("S126", "S", "4.2", "name bound by for, except, with or case is used outside its block",
         "use a fresh name for each such binding and do not use it after the block"),
    Rule("S127", "S", "4.4", "`case NAME:` captures instead of comparing",
         "write the qualified constant, such as `case Color.RED:`", autofix=True),
    Rule("S128", "S", "4.2", "type not in the 2027 edition",
         "use int, bool, str, bytes, tuple, frozenset, frozendict, frozen dataclasses, Enum, list, dict, set"),
    Rule("S129", "S", "4.8, 4.3 O10", "class form not in the subset",
         "use @dataclass(slots=True) or @dataclass(frozen=True, slots=True) with no other option, Enum, Exception, "
         "Protocol or (Capability, Protocol); no class attributes", autofix=True),
    Rule("S130", "S", "4.9", "`await` in expression position",
         "`await` may only be a statement, the whole return value, or the whole right side of a plain "
         "assignment; split the statement", autofix=True),
    Rule("S131", "S", "4.9", "coroutine object stored or dropped",
         "await the call directly, or write it directly in gather(...) or gather_all(...)"),
    Rule("S132", "S", "4.9", "asyncio API",
         "use adder.aio.gather or gather_all; there is no create_task, TaskGroup, timeout or sleep",
         autofix=True),
    Rule("S133", "S", "4.9", "malformed gather or gather_all",
         "gather takes 2 to 6 calls; gather_all takes one generator expression of calls and limit >= 1"),
    Rule("S134", "S", "4.9", "lambda in a gather_all generator captures the generator's variable",
         "pass the value as an ordinary argument instead of capturing it"),
    Rule("S138", "S", "4.8", "decorator not in the subset",
         "use only dataclass, mutating, invariant, ghost, lemma, opaque, transparent and trusted"),
    Rule("S139", "S", "4.3 O3", "`Mut` parameter or `@mutating` self is rebound",
         "the caller would not see the new object; use `xs.clear()` then `xs.extend(...)`", autofix=True),
    # --- clarity (4.4) ----------------------------------------------------------------------------
    Rule("C201", "C", "4.10", "`== None`", "`is None`", autofix=True),
    Rule("C202", "C", "4.4", "`zip` without `strict=True`", "`zip(a, b, strict=True)`", autofix=True),
    Rule("C203", "C", "4.4", "`for`/`while` with `else`", "use a flag variable or a helper function"),
    Rule("C204", "C", "4.4", "chained assignment `a = b = x`", "assign each name separately"),
    Rule("C205", "C", "4.4", "slice assignment", "build a new list, or use explicit index writes"),
    Rule("C206", "C", "4.4", "comparison chain in mixed directions",
         "chain only < and <=, or only > and >=; split the rest with `and`"),
    Rule("C207", "C", "4.4", "assignment expression `:=`", "assign in a separate statement"),
    # --- types (docs/spec/m1.md, sections 2 and 3) --------------------------------------------------
    Rule("U001", "U", "15.1", "in the edition, but this checker does not support it yet",
         "nothing is wrong with the program; this part of it is not checked", stage="types"),
    Rule("S401", "S", "4.2", "undefined name", "define or import the name; `_` can only be assigned", autofix=True, stage="types"),
    Rule("S402", "S", "4.2", "name may be used before it has a value",
         "assign it on every path that reaches this point", stage="types"),
    Rule("S403", "S", "4.2", "a name has one type and one definition", "use a different name", stage="types"),
    Rule("S404", "S", "4.2", "missing or malformed annotation",
         "annotate every parameter, result and field: int, bool, str, None, tuple[T, ...], tuple[A, B], list[T], "
         "dict[K, V], a data class, or a union of these", stage="types"),
    Rule("S405", "S", "4.2", "union members cannot be told apart at run time",
         "wrap the alternatives in frozen dataclasses", stage="types"),
    Rule("S406", "S", "4.2, 4.3 O3", "parameter-only type used elsewhere",
         "Mut, Own, Sequence, Mapping and Callable belong at the outermost level of a parameter annotation; copy a "
         "Sequence with tuple(xs) to keep it", stage="types"),
    Rule("S407", "S", "4.2", "dictionary key, set element or field of a frozen class with a mutable type",
         "use a tuple instead of a list, a dict's items as a tuple of pairs, or a class that is not frozen", stage="types"),
    Rule("C408", "C", "4.2", "the type of an empty or None value is not known", "annotate the variable: "
         "`xs: list[int] = []`", autofix=True, stage="types"),
    Rule("C409", "C", "4.4", "value computed and not used", "remove it, or assign it to `_`", stage="types"),
    Rule("S410", "S", "4.2", "type mismatch", "convert the value explicitly, or narrow it with `is not None`, "
         "`isinstance` or `match`", autofix=True, stage="types"),
    Rule("S411", "S", "4.2", "`==` or `in` between values that are not comparable",
         "compare values of one type; compare Sequences with `tuple(a) == tuple(b)`", stage="types"),
    Rule("S412", "S", "4.2", "ordering is not defined on this type", "compare or sort by a key of type int, str or a "
         "fixed tuple of them", stage="types"),
    Rule("C413", "C", "4.2", "condition is not `bool`", "write `len(xs) > 0`, `n != 0` or `x is not None`",
         autofix=True, stage="types"),
    Rule("S414", "S", "4.4", "operation not in the subset", "use an operation listed in the skill file", stage="types"),
    Rule("S415", "S", "4.4", "arguments do not fit the parameters", "pass each parameter once; pass a variable to a "
         "Mut parameter", stage="types"),
    Rule("S416", "S", "4.4", "procedure called inside an expression", "give the call a statement of its own: "
         "`y = xs.pop()`", stage="types"),
    Rule("S417", "S", "4.3 O10a", "function used as a value", "pass it directly as an argument; if it can fail, call "
         "it in a lambda", stage="types"),
    Rule("S418", "S", "4.6", "recursion through a function value", "call the function directly and give it a "
         "`decreases` measure", stage="types"),
    Rule("S419", "S", "4.2, 4.4", "operator not defined on these types", "convert first; `int(flag)` turns a bool into "
         "0 or 1", autofix=True, stage="types"),
    Rule("S420", "S", "4.4", "`match` does not cover every case", "add the missing case", stage="types"),
    Rule("S421", "S", "4.4", "a path ends without returning a value", "end every path with `return` or `raise`",
         stage="types"),
    Rule("S422", "S", "4.5", "not an exception that can be raised, caught or declared",
         "define `class E(Exception)` in this module, or use ValueError, KeyError, IndexError or ZeroDivisionError",
         stage="types"),
    Rule("S423", "S", "4.5", "`finally` calls a function that can raise", "move the call out of `finally`", stage="types"),
    Rule("S424", "S", "5.3, 5.5", "misuse of a specification construct", "specifications are pure; `old(...)` takes "
         "parameters, `done(...)` the expression the loop iterates over; an invariant can name the `i` of `for i in range(...)` "
         "and `for i, x in enumerate(...)`, but no other loop variable", stage="types"),
    Rule("S425", "S", "4.3 O8", "copy would share mutable elements", "`clone(xs)`, or build each element again; "
         "for `d.get(k)`, test `k in d` and use `d[k]`", stage="types"),
    Rule("S426", "S", "4.4", "statement that can never run", "delete it; in a branch that the types exclude, write "
         "`assert_never(x)`", stage="types"),
    Rule("S427", "S", "8.1", "a `@trusted` function shares something mutable with its caller",
         "pass and return values: `tuple[T, ...]` instead of a list, a frozen dataclass or a tuple of pairs instead of a "
         "dict", stage="types"),
    Rule("S428", "S", "8.1", "the contract of a `@trusted` function can call the function itself",
         "state the contract without it: an assumption about itself can contradict itself", stage="types"),
    Rule("S429", "S", "4.10", "the result would depend on the order of a set", "loop over `sorted(s)`. For elements without "
         "an order, sort the keys, such as `sorted({x.name for x in s})`, or keep a tuple. `sum`, `all`, `any`, `len`, "
         "`min`, `max`, `sorted` and set comprehensions take a set directly, without `key=`", autofix=True, stage="types"),
    # --- ownership (docs/spec/m1.md, section 4.4) ----------------------------------------------------
    Rule("S501", "S", "4.3 O2", "value used after it was handed over", "`clone(xs)` before the hand-over, or use the "
         "value first", stage="borrow"),
    Rule("S502", "S", "4.3 B, O6, O11", "value changed while something still refers to it", "finish the loop or the use "
         "of the view first; loop over `tuple(xs)` to change `xs`", stage="borrow"),
    Rule("S503", "S", "4.3 O5", "one call changes or takes over an argument and also receives it elsewhere",
         "pass `clone(xs)` for one of them, or split the call", stage="borrow"),
    Rule("S504", "S", "4.3 O4", "borrowed value returned, stored or handed over", "return `clone(xs)`, or take an "
         "`Own[...]` parameter", stage="borrow"),
    Rule("S505", "S", "4.3 O3, O7", "change through a read-only name", "take a `Mut[...]` parameter; for an element, write "
         "the full path, such as `grid[i].append(x)`", stage="borrow"),
    Rule("S506", "S", "4.3 O2", "element taken out of its container by plain assignment", "`xs.pop(i)`, "
         "`xs[i], xs[j] = xs[j], xs[i]` with plain indices, or `clone(xs[i])`", stage="borrow"),
    Rule("S507", "S", "4.3", "name owns its value on one path and borrows it on another", "use two names",
         stage="borrow"),
    Rule("S508", "S", "4.3 O12", "name bound to a temporary pair that refers to a mutable value",
         "unpack it: `for k, v in d.items():`", stage="borrow"),
    # --- deferred ---------------------------------------------------------------------------------
    Rule("D301", "D", "4.4", "generators and `yield`", "build and return a list or tuple"),
    Rule("D302", "D", "4.3 O10a", "nested function or class definition", "define it at module top level"),
    Rule("D303", "D", "4.4", "map, filter, iter, next", "use a comprehension or a for loop"),
    Rule("D304", "D", "4.8", "inheritance or `super()`", "use a closed union `type T = A | B` or a Protocol"),
    Rule("D305", "D", "4.4", "slice with a step", "use a comprehension over indices"),
    Rule("D306", "D", "4.9", "`async for`, async comprehensions and async generators",
         "use gather_all, or await calls one at a time"),
    Rule("D307", "D", "4.2", "floating point", "use integers (for money, integer cents) and `//`"),
    Rule("D308", "D", "4.4", "`*args`, `**kwargs` and star unpacking", "pass a tuple or a dataclass"),
)

RULES: dict[str, Rule] = {rule.code: rule for rule in _ALL}
assert len(RULES) == len(_ALL), "duplicate rule code"


def rules_markdown() -> str:
    """The rule table as it appears in the skill file. Generated, so it cannot drift from the code."""
    out = ["| code | class | rule | write instead | autofix | design |", "|---|---|---|---|---|---|"]
    for rule in _ALL:
        fix = "yes" if rule.autofix else ""
        rewrite = rule.rewrite.replace("|", "\\|")
        title = rule.title.replace("|", "\\|")
        out.append(f"| {rule.code} | {rule.category} | {title} | {rewrite} | {fix} | {rule.design} |")
    return "\n".join(out)
