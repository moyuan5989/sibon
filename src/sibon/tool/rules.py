"""The registry of L0 rules. Codes are stable: tools and agents may key on them.

Category letters: S soundness, C clarity, D deferred. X is for files
the checker cannot read as Sibon at all, U for parts of the edition it does not implement yet.
`stage` is the first checker stage that enforces the rule.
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
    title: str
    rewrite: str
    autofix: bool = False
    stage: Stage = "syntax"


_ALL: tuple[Rule, ...] = (
    # --- files ---------------------------------------------------------------------------------
    Rule("X001", "X", "the file does not parse as Python", "fix the syntax error"),
    Rule("X002", "X", "unknown edition", "use `# sibon: 2027` as the first line"),
    Rule("X003", "X", "the code is nested too deeply to check",
         "split the expression or the function; a long `elif` chain can be a `match` or a dictionary"),
    # --- module structure and imports -----------------------------------------------------------
    Rule("S101", "S", "module top level runs code",
         "keep only imports, type aliases, classes, functions and constants at top level"),
    Rule("S102", "S", "import of a module outside the whitelist",
         "import only Sibon modules, sibon, typing, dataclasses, enum, collections, collections.abc, annotated_types; "
         "import a library in the body of a `@trusted` function; reach the outside world through a capability parameter"),
    Rule("S103", "S", "`import *`, a lazy import, or an import that is not at module top level",
         "import names explicitly, at the top of the module"),
    Rule("S104", "S", "imported name is not available",
         "use the exported vocabulary; there is no Any, cast, TypeIs, TYPE_CHECKING, NamedTuple, TypedDict, IntEnum, StrEnum or Flag"),
    Rule("S105", "S", "dynamic feature",
         "eval, exec, getattr, setattr, globals, locals, vars, type(), id(), hash() and friends do not exist; "
         "use isinstance, match or explicit fields"),
    Rule("S106", "S", "double-underscore name", "rename it; a class can define `__len__`, `__str__`, `__getitem__`, `__contains__` and operators, and code uses them as `len(x)`"),
    Rule("S107", "S", "ambient authority",
         "use trace(...) for debugging output, or take a capability parameter", autofix=True),
    Rule("S108", "S", "`SPEC` used outside `if SPEC:`",
         "import SPEC from sibon under its own name and use it only as `if SPEC:` without `else`"),
    Rule("S109", "S", "a name of the language is shadowed", "choose another name"),
    Rule("S110", "S", "`global`, `nonlocal`, or `del` of a name",
         "pass state as a Mut parameter; let a name go out of scope instead of deleting it"),
    Rule("S111", "S", "`is` compares identity", "use `==`; `is` is only for `None` and members of an Enum class", autofix=True),
    Rule("S112", "S", "lambda outside an argument position",
         "write the lambda directly as a call argument, or use a named top-level function"),
    Rule("S113", "S", "default argument is not an immutable constant",
         "use a constant such as `()` or `None`, and create the value inside the function", autofix=True),
    Rule("S114", "S", "`[x] * n` with a mutable element shares one object n times",
         "`[x for _ in range(n)]`", autofix=True),
    Rule("S115", "S", "iterator or view object stored",
         "use enumerate, zip, reversed, .items(), .keys() and .values() directly in a for, a comprehension or a consuming call"),
    Rule("S116", "S", "generator expression outside an allowed consumer",
         "pass it directly to all, any, sum, min, max, tuple, list, set, frozenset, sorted, str.join or gather_all; "
         "or use a list comprehension"),
    Rule("S117", "S", "handler catches a broad or abort-class exception",
         "name the specific exception classes; MemoryError, OverflowError, RecursionError, KeyboardInterrupt, "
         "SystemExit and cancellation cannot be caught"),
    Rule("S118", "S", "builtin exception that user code may not raise",
         "define your own exception class, use an allowed builtin such as ValueError or TypeError, or return `T | None`"),
    Rule("S119", "S", "`except*`", "catch the specific exception with `except`"),
    Rule("S120", "S", "`finally` changes control flow",
         "move the return, break, continue, raise or await after the try statement"),
    Rule("S121", "S", "bare `raise` outside an except block", "raise a specific exception"),
    Rule("S122", "S", "string formatting that reads attributes or depends on the version",
         "use str or int fields with literal width, fill and alignment, precision for str or +, 0, grouping and d, x, X, o, b for int"),
    Rule("S123", "S", "specification clause in the wrong place",
         "contracts (requires, ensures, raises, decreases, diverges) go in the `if SPEC:` block that starts the "
         "function; invariant and decreases in the block that starts a loop; proof steps come after them, or in a block of their own"),
    Rule("S124", "S", "ghost code affects execution",
         "proof blocks may not return, break, continue, raise, await or assign executable variables"),
    Rule("S125", "S", "ghost variable name is not fresh",
         "give the ghost variable a name not used by executable code, globals or builtins"),
    Rule("S126", "S", "value that for, except, with or case gave a name is used outside the block",
         "assign to the name first, or keep the value in another variable inside the block"),
    Rule("S127", "S", "`case NAME:` captures instead of comparing",
         "write the qualified constant, such as `case Color.RED:`", autofix=True),
    Rule("S128", "S", "type not in the 2027 edition",
         "use int, bool, str, tuple, frozenset, dataclasses, Enum, list, dict, set"),
    Rule("S129", "S", "class form not in the subset",
         "use a class whose `__init__` gives every field a value, @dataclass or @dataclass(frozen=True) with no other option than "
         "slots=True, Enum, Exception, Protocol or (Capability, Protocol); no class attributes"),
    Rule("S130", "S", "`await` in expression position",
         "`await` may only be a statement, the whole return value, or the whole right side of a plain "
         "assignment; split the statement", autofix=True),
    Rule("S131", "S", "coroutine object stored or dropped",
         "await the call directly, or write it directly in gather(...) or gather_all(...)"),
    Rule("S132", "S", "asyncio API",
         "use sibon.aio.gather or gather_all; there is no create_task, TaskGroup, timeout or sleep",
         autofix=True),
    Rule("S133", "S", "malformed gather or gather_all",
         "gather takes 2 to 6 calls; gather_all takes one generator expression of calls and limit >= 1"),
    Rule("S134", "S", "lambda in a gather_all generator captures the generator's variable",
         "pass the value as an ordinary argument instead of capturing it"),
    Rule("S138", "S", "decorator not in the subset",
         "use only dataclass, property, staticmethod, classmethod, mutating, implements, invariant, ghost, lemma, opaque, transparent and trusted"),
    Rule("S139", "S", "`Mut` parameter or `@mutating` self is rebound",
         "the caller would not see the new object; use `xs.clear()` then `xs.extend(...)`", autofix=True),
    Rule("S140", "S", "wrong name for an expression in a contract",
         "a definition such as `paid = [...]` stands above the clauses of the block that use it, and its name means nothing else"),
    Rule("S141", "S", "a class and the model that it implements do not fit together",
         "both classes have the same public methods with the same parameters and results; the class has one method that returns the model; "
         "the model is a plain class that refuses with `raise` before it changes anything", stage="types"),
    # --- clarity ----------------------------------------------------------------------------------
    Rule("C201", "C", "`== None`", "`is None`", autofix=True),
    Rule("C202", "C", "`zip` without `strict=True`", "`zip(a, b, strict=True)`", autofix=True),
    Rule("C203", "C", "`for`/`while` with `else`", "use a flag variable or a helper function"),
    Rule("C204", "C", "chained assignment `a = b = x`", "assign each name separately"),
    Rule("C206", "C", "comparison chain in mixed directions",
         "chain only < and <=, only > and >=, or only ==; split the rest with `and`"),
    Rule("C207", "C", "assignment expression `:=`", "assign in a separate statement"),
    # --- types --------------------------------------------------------------------------------------
    Rule("U001", "U", "in the language, but not in this version of the checker",
         "write it as the message says, or keep this part in an ordinary Python module", stage="types"),
    Rule("S401", "S", "undefined name", "define or import the name; `_` can only be assigned", autofix=True, stage="types"),
    Rule("S402", "S", "name may be used before it has a value",
         "assign it on every path that reaches this point", stage="types"),
    Rule("S403", "S", "a name has one type and one definition", "use a different name", stage="types"),
    Rule("S404", "S", "missing or malformed annotation",
         "annotate every parameter, result and field: int, bool, str, None, tuple[T, ...], tuple[A, B], list[T], "
         "dict[K, V], a data class, or a union of these", stage="types"),
    Rule("S405", "S", "union members cannot be told apart at run time",
         "wrap the alternatives in frozen dataclasses", stage="types"),
    Rule("S406", "S", "parameter-only type used elsewhere",
         "Mut, Own, Sequence, Mapping and Callable belong at the outermost level of a parameter annotation; copy a "
         "Sequence with tuple(xs) to keep it", stage="types"),
    Rule("S407", "S", "dictionary key, set element or field of a frozen class with a mutable type",
         "use a tuple instead of a list, a dict's items as a tuple of pairs, or a class that is not frozen", stage="types"),
    Rule("S408", "S", "annotation uses a name before it has a value",
         "add `from __future__ import annotations` before the other imports", autofix=True),
    Rule("C408", "C", "the type of an empty or None value is not known", "annotate the variable: "
         "`xs: list[int] = []`", stage="types"),
    Rule("C409", "C", "value computed and not used", "remove it, or assign it to `_`", stage="types"),
    Rule("S410", "S", "type mismatch", "convert the value explicitly, or narrow it with `is not None`, "
         "`isinstance` or `match`", autofix=True, stage="types"),
    Rule("S411", "S", "`==` or `in` between values that are not comparable",
         "compare values of one type; compare Sequences with `tuple(a) == tuple(b)`", stage="types"),
    Rule("S412", "S", "ordering is not defined on this type", "compare or sort by a key of type int, str or a "
         "fixed tuple of them", stage="types"),
    Rule("C413", "C", "condition that is not clear", "write `len(xs) > 0`, `n != 0` or `x is not None`",
         autofix=True, stage="types"),
    Rule("S414", "S", "operation not in the subset", "use an operation that the type has, or name a value before its parts are read", stage="types"),
    Rule("S415", "S", "arguments do not fit the parameters", "pass each parameter once; pass a variable to a "
         "Mut parameter", stage="types"),
    Rule("S416", "S", "a call that changes something, after another part of the statement",
         "give the call a statement of its own, such as `y = xs.pop()`, or let it come first: `xs.pop() + len(ys)`", stage="types"),
    Rule("S417", "S", "function used as a value", "pass it directly as an argument; if it can fail, call "
         "it in a lambda", stage="types"),
    Rule("S418", "S", "recursion through a function value", "call the function directly and give it a "
         "`decreases` measure", stage="types"),
    Rule("S419", "S", "operator not defined on these types", "convert first; `int(flag)` turns a bool into "
         "0 or 1", autofix=True, stage="types"),
    Rule("S420", "S", "`match` does not cover every case", "add the missing case", stage="types"),
    Rule("S421", "S", "a path ends without returning a value", "end every path with `return` or `raise`",
         stage="types"),
    Rule("S422", "S", "not an exception that can be raised, caught or declared",
         "define `class E(Exception)` in this module, or use an allowed builtin such as ValueError or LookupError",
         stage="types"),
    Rule("S423", "S", "`finally` calls a function that can raise", "move the call out of `finally`", stage="types"),
    Rule("S424", "S", "misuse of a specification construct", "specifications are pure; `old(...)` takes "
         "parameters, `done(...)` the expression the loop iterates over; an invariant can name the `i` of `for i in range(...)` "
         "and `for i, x in enumerate(...)`, but no other loop variable", stage="types"),
    Rule("S425", "S", "copy would share mutable elements", "`clone(xs)`, or build each element again; "
         "for `d.get(k)`, test `k in d` and use `d[k]`", stage="types"),
    Rule("S426", "S", "statement that can never run", "delete it; in a branch that the types exclude, write "
         "`assert_never(x)`", stage="types"),
    Rule("S427", "S", "a `@trusted` function shares something mutable with its caller",
         "pass and return values: `tuple[T, ...]` instead of a list, a frozen dataclass or a tuple of pairs instead of a "
         "dict", stage="types"),
    Rule("S428", "S", "the contract of a `@trusted` function can call the function itself",
         "state the contract without it: an assumption about itself can contradict itself", stage="types"),
    Rule("S429", "S", "the result would depend on the order of a set", "loop over `sorted(s)`. For elements without "
         "an order, sort the keys, such as `sorted({x.name for x in s})`, or keep a tuple. `sum`, `all`, `any`, `len`, "
         "`min`, `max`, `sorted` and set comprehensions take a set directly, without `key=`", autofix=True, stage="types"),
    # --- ownership -----------------------------------------------------------------------------------
    Rule("S501", "S", "value used after it was handed over", "`clone(xs)` before the hand-over, or use the "
         "value first", stage="borrow"),
    Rule("S502", "S", "value changed while something still refers to it", "finish the loop or the use "
         "of the view first; loop over `tuple(xs)` to change `xs`", stage="borrow"),
    Rule("S503", "S", "one call changes or takes over an argument and also receives it elsewhere",
         "pass `clone(xs)` for one of them, or split the call", stage="borrow"),
    Rule("S504", "S", "borrowed value returned, stored or handed over", "return `clone(xs)`, or take an "
         "`Own[...]` parameter", stage="borrow"),
    Rule("S505", "S", "change through a read-only name", "take a `Mut[...]` parameter; for an element, write "
         "the full path, such as `grid[i].append(x)`", stage="borrow"),
    Rule("S506", "S", "element taken out of its container by plain assignment", "`xs.pop(i)`, "
         "`xs[i], xs[j] = xs[j], xs[i]` with plain indices, or `clone(xs[i])`", stage="borrow"),
    Rule("S507", "S", "name owns its value on one path and borrows it on another", "use two names",
         stage="borrow"),
    Rule("S508", "S", "name bound to a temporary pair that refers to a mutable value",
         "unpack it: `for k, v in d.items():`", stage="borrow"),
    Rule("S509", "S", "method changes its object without `@mutating`", "put `@mutating` above the method; properties, invariants, ghost "
         "functions and special methods only read `self`", autofix=True, stage="borrow"),
    # --- deferred ---------------------------------------------------------------------------------
    Rule("D301", "D", "generators and `yield`", "build and return a list or tuple"),
    Rule("D302", "D", "nested function or class definition", "define it at module top level"),
    Rule("D303", "D", "map, filter, iter, next", "use a comprehension or a for loop"),
    Rule("D304", "D", "form of inheritance not in the subset", "use one base class of the same module, or a union `type T = A | B`"),
    Rule("D305", "D", "unsupported slice step", "use `[::-1]` to reverse, or a comprehension over indices"),
    Rule("D306", "D", "`async for`, async comprehensions and async generators",
         "use gather_all, or await calls one at a time"),
    Rule("D307", "D", "floating point", "use integers (for money, integer cents) and `//`"),
    Rule("D308", "D", "`*args`, `**kwargs`, or a star outside a list, tuple or set display", "pass a tuple or a dataclass"),
)

RULES: dict[str, Rule] = {rule.code: rule for rule in _ALL}
assert len(RULES) == len(_ALL), "duplicate rule code"


def rules_markdown() -> str:
    """The rule table as it appears in the skill file. Generated, so it cannot drift from the code."""
    out = ["| code | class | rule | write instead | autofix |", "|---|---|---|---|---|"]
    for rule in _ALL:
        fix = "yes" if rule.autofix else ""
        rewrite = rule.rewrite.replace("|", "\\|")
        title = rule.title.replace("|", "\\|")
        out.append(f"| {rule.code} | {rule.category} | {title} | {rewrite} | {fix} |")
    return "\n".join(out)
