# Writing Adder (edition 2027) — skill file v0

Adder is Python with fewer constructs and a precise meaning. A module whose first line is
`# adder: 2027` is checked by `adder`; everything else is ordinary Python. Adder code runs
unchanged on CPython 3.15.

This version of the skill file goes with the **syntax-level** checker only. Types, ownership,
contracts and proofs are not checked yet, so `adder check` passing means "the constructs are in the
subset", not "the program is verified".

## The loop

1. Write the signature and the contract first, in an `if SPEC:` block at the top of the function.
2. Run `adder check FILE`. Fix one diagnostic at a time, the first one first.
3. Run `adder fix FILE` to apply every mechanical rewrite (diagnostics that say `autofix:`).
4. For anything else, `adder rules CODE` explains the rule and what to write instead.
5. Repeat until `adder check` exits 0.

Use `adder check --json` when a program reads the output: one JSON object per line, schema
`adder.diag/1`, with the rule code, span, message, rewrite and (if any) the autofix edits.

## Integrity

- Do not weaken a contract, add `assume`, or mark a function `@trusted` to make a check pass, unless
  you were asked to. If you cannot meet a contract, say which one and why.
- `@trusted` bodies are not checked at all: their contracts become axioms that a human must approve.

## Where specifications go

```python
from adder import SPEC, decreases, ensures, invariant, requires

def lower_bound(xs: tuple[int, ...], target: int) -> int:
    if SPEC:                                   # contract block: first statement of the function
        requires(all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs))))
        ensures(lambda r: 0 <= r <= len(xs))
    lo, hi = 0, len(xs)
    while lo < hi:
        if SPEC:                               # loop block: first statement of the loop body
            invariant(0 <= lo <= hi <= len(xs))
            decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    return lo
```

- Contract block: `requires`, `ensures`, `raises`, `decreases`, `diverges`.
- Loop block: `invariant`, `decreases`.
- Any other `if SPEC:` block is a proof block: ghost assignments to fresh names, `assert`,
  `assume`, `prove`, `reveal`, lemma calls. It may not return, raise, break, await or assign a
  variable the executable code uses.
- `SPEC` is only ever written as `if SPEC:`, with no `else`.

## Habits to drop

Generated from the checker's rule table (`adder rules --markdown`); do not edit by hand.

<!-- rules:begin -->
| code | class | rule | write instead | autofix | design |
|---|---|---|---|---|---|
| X001 | X | the file does not parse as Python | fix the syntax error |  | 4.1 |
| X002 | X | unknown edition | use `# adder: 2027` as the first line |  | 4.1 |
| S101 | S | module top level runs code | keep only imports, type aliases, classes, functions and immutable constants at top level |  | 4.1 |
| S102 | S | import of a module outside the whitelist | import only Adder modules, adder, typing, dataclasses, enum, collections.abc, annotated_types; reach the outside world through a capability parameter |  | 4.1 |
| S103 | S | `import *`, or an import that is not at module top level | import names explicitly, at the top of the module |  | 4.1 |
| S104 | S | imported name is not available | use the exported vocabulary; there is no Any, cast, TypeIs, TYPE_CHECKING, NamedTuple, TypedDict, IntEnum, StrEnum or Flag |  | 4.1, 4.2 |
| S105 | S | dynamic feature | eval, exec, getattr, setattr, globals, locals, vars, type(), id(), hash() and friends do not exist; use isinstance, match or explicit fields |  | 4.1, 4.3 O9 |
| S106 | S | double-underscore name | rename it; names starting with `__` cannot appear |  | 4.1 |
| S107 | S | ambient authority | use trace(...) for debugging output, or take a capability parameter | yes | 4.7 |
| S108 | S | `SPEC` used outside `if SPEC:` | import SPEC from adder under its own name and use it only as `if SPEC:` without `else` |  | 4.1, 5.1 |
| S109 | S | a builtin name is shadowed | choose another name |  | 4.2 |
| S110 | S | `global`, `nonlocal` or `del` | pass state as a Mut parameter; let a name go out of scope instead of deleting it |  | 4.4 |
| S111 | S | `is` compares identity | use `==`; `is` is only for `None` | yes | 4.3 O9 |
| S112 | S | lambda outside an argument position | write the lambda directly as a call argument, or use a named top-level function |  | 4.3 O10a |
| S113 | S | mutable default argument | use an immutable default such as `()`, or create the value inside the function | yes | 4.3 O10 |
| S114 | S | `[x] * n` with a mutable element shares one object n times | `[x for _ in range(n)]` | yes | 4.3 O8 |
| S115 | S | iterator or view object stored | use enumerate, zip, reversed, .items(), .keys() and .values() directly in a for, a comprehension or a consuming call |  | 4.3 O12 |
| S116 | S | generator expression outside an allowed consumer | pass it directly to all, any, sum, min, max, tuple, list, set, frozenset, sorted, str.join or gather_all; or use a list comprehension |  | 4.4 |
| S117 | S | handler catches a broad or abort-class exception | name the specific exception classes; MemoryError, OverflowError, RecursionError, KeyboardInterrupt, SystemExit and cancellation cannot be caught |  | 4.5 |
| S118 | S | builtin exception that user code may not raise | define your own exception class, or return `T \| None`; only ValueError, KeyError, IndexError and ZeroDivisionError may be raised |  | 4.5 |
| S119 | S | `except*` | catch the specific exception with `except` |  | 4.5 |
| S120 | S | `finally` changes control flow | move the return, break, continue, raise or await after the try statement |  | 4.5 |
| S121 | S | bare `raise` outside an except block | raise a specific exception |  | 4.5 |
| S122 | S | string formatting that reads attributes or depends on the version | use an f-string with plain `{name}` fields of type str or int |  | 4.4 |
| S123 | S | specification clause in the wrong place | contracts (requires, ensures, raises, decreases, diverges) go in the `if SPEC:` block that starts the function; invariant and decreases in the block that starts a loop; assume, prove and reveal in proof blocks |  | 5.1 |
| S124 | S | ghost code affects execution | proof blocks may not return, break, continue, raise, await or assign executable variables |  | 5.5 |
| S125 | S | ghost variable name is not fresh | give the ghost variable a name not used by executable code, globals or builtins |  | 5.5 |
| S126 | S | name bound by for, except, with or case is used outside its block | use a fresh name for each such binding and do not use it after the block |  | 4.2 |
| S127 | S | `case NAME:` captures instead of comparing | write the qualified constant, such as `case Color.RED:` | yes | 4.4 |
| S128 | S | type not in the 2027 edition | use int, bool, str, bytes, tuple, frozenset, frozendict, frozen dataclasses, Enum, list, dict, set |  | 4.2 |
| S129 | S | class form not in the subset | use @dataclass(slots=True) or @dataclass(frozen=True, slots=True) with no other option, Enum, Exception, Protocol or (Capability, Protocol); no class attributes | yes | 4.8, 4.3 O10 |
| S130 | S | `await` in expression position | `await` may only be a statement, the whole return value, or the whole right side of a plain assignment; split the statement | yes | 4.9 |
| S131 | S | coroutine object stored or dropped | await the call directly, or write it directly in gather(...) or gather_all(...) |  | 4.9 |
| S132 | S | asyncio API | use adder.aio.gather or gather_all; there is no create_task, TaskGroup, timeout or sleep | yes | 4.9 |
| S133 | S | malformed gather or gather_all | gather takes 2 to 6 calls; gather_all takes one generator expression of calls and limit >= 1 |  | 4.9 |
| S134 | S | lambda in a gather_all generator captures the generator's variable | pass the value as an ordinary argument instead of capturing it |  | 4.9 |
| S138 | S | decorator not in the subset | use only dataclass, mutating, invariant, ghost, lemma, opaque, transparent and trusted |  | 4.8 |
| S139 | S | `Mut` parameter or `@mutating` self is rebound | the caller would not see the new object; use `xs.clear()` then `xs.extend(...)` | yes | 4.3 O3 |
| C201 | C | `== None` | `is None` | yes | 4.10 |
| C202 | C | `zip` without `strict=True` | `zip(a, b, strict=True)` | yes | 4.4 |
| C203 | C | `for`/`while` with `else` | use a flag variable or a helper function |  | 4.4 |
| C204 | C | chained assignment `a = b = x` | assign each name separately |  | 4.4 |
| C205 | C | slice assignment | build a new list, or use explicit index writes |  | 4.4 |
| C206 | C | comparison chain in mixed directions | chain only < and <=, or only > and >=; split the rest with `and` |  | 4.4 |
| C207 | C | assignment expression `:=` | assign in a separate statement |  | 4.4 |
| D301 | D | generators and `yield` | build and return a list or tuple |  | 4.4 |
| D302 | D | nested function or class definition | define it at module top level |  | 4.3 O10a |
| D303 | D | map, filter, iter, next | use a comprehension or a for loop |  | 4.4 |
| D304 | D | inheritance or `super()` | use a closed union `type T = A \| B` or a Protocol |  | 4.8 |
| D305 | D | slice with a step | use a comprehension over indices |  | 4.4 |
| D306 | D | `async for`, async comprehensions and async generators | use gather_all, or await calls one at a time |  | 4.9 |
| D307 | D | floating point | use integers (for money, integer cents) and `//` |  | 4.2 |
| D308 | D | `*args`, `**kwargs` and star unpacking | pass a tuple or a dataclass |  | 4.4 |
<!-- rules:end -->
