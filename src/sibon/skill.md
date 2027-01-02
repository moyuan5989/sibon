# Writing Sibon (edition 2027)

Sibon is Python with fewer constructs and a precise meaning. A module whose first line is
`# sibon: 2027` is checked by `sibon`; everything else is ordinary Python. Sibon code runs
unchanged on CPython 3.12 or newer. Use the same version to check and run it.

On Python 3.12 and 3.13, put `from __future__ import annotations` after the module docstring and before other imports
if an annotation names the class being defined or a name defined later. This postpones evaluation without changing what Sibon checks.

`sibon check` checks syntax, types and ownership, and then proves the contracts. It exits with 0 only if everything in the
file and everything that it relies on is proved. Trusted functions and `assume` do not change the exit code: they are listed,
and with `--json` the `status` of the last record is `proved` only if there are none. `--fast` leaves out the proofs. `U001` marks a part of the language that this version
does not have; the message says what to write instead.

## The loop

1. Before you write code, write the rules, from the request alone. See "Rules". They go into a Sibon file of their own, such as `rules.py`.
2. Write the module as you would write Python, within the subset. A `raise` needs no declaration, and most functions need no contract.
3. Run `sibon fix FILE`, then `sibon check --fast FILE`. Fix one diagnostic at a time, the first one first. `sibon rules CODE` explains a rule of the
   language and what to write instead.
4. Run `sibon test rules.py`. It calls every rule with small and random arguments, and with objects that calls of their methods have made.
   When a rule fails, read the sentence of the request again. If the code is wrong, change the code. Change a rule only if the request
   says something else, never because the code does something else.
5. Run `sibon check rules.py`. It tries to prove the rules for all arguments, together with what they use from the module. The verdict says what to do:

| verdict | meaning | what to do |
|---|---|---|
| `proved` | holds for all arguments, if the functions it names are proved too | nothing |
| `refuted` | the call that is shown fails when it is run | change the code or the contract that is wrong; if no calls lead to the object that is shown, add an `@invariant` that excludes it; if the function is private, add a `requires` |
| `unproved` | not proved, and no call was found that fails | run again with `--suggest`; if that finds nothing, `--fn NAME` shows which part is open and what is known there |
| `unknown` | the solver reached its limit, which says nothing about the goal | split the proof with `assert` or a lemma |
| `contradictory` | no arguments satisfy the `requires` clauses, or no result satisfies the contract of a trusted function | correct the contract that is named |
| `trusted` | not proved: the contract of a `@trusted` function is an assumption | test it with `sibon test --run-trusted`, if you may run the body |
| `unsupported` | the verifier does not cover a construct yet: a refinement inside `Callable[...]`, comparing lists of records that contain dictionaries | rewrite it, or report it; it is not verified |

`--json` prints one JSON object per line: `sibon.diag/1` (rule code, span, message, rewrite, autofix edits),
`sibon.verdict/1`, `sibon.goal/1` (with the counterexample), `sibon.suggestion/1`, at the end `sibon.end/1` (its `status` is
`proved` when nothing is left, or `proved under assumptions` with the names of trusted functions; `bare` names the functions without
`ensures`, for which only the absence of errors is proved) and, from `sibon test`, `sibon.test/1`.

`sibon check --suggest --fn NAME FILE` looks for missing invariants, measures and postconditions of callees. What it
prints is already proved, so add it as it is. It knows the usual loops: sums, filters, searches, counters. It can take half a
minute, and "goals are still open" means that you have to find the rest.

`sibon check --fn NAME FILE` is for writing a proof. For every open goal it shows the parts that are open and the facts that are known there: clauses, branches,
loop invariants, assertions, and what calls promise, in the words of the caller. If a fact is missing that you expect, find out where it should come
from and put an `assert` there. If all facts are there, the step from them to the goal is too large: add an `assert` in between, or a lemma that needs
an induction. Work on goals first that others use; the output names them.

Errors come first in the output: calls that you can paste into a test and that fail. Fix all of them. While there are any, the open goals are only named.

You are done when `sibon test rules.py` reports no error, `sibon check` says that no calls of public functions were found that fail, and your tests pass. `unproved`
and `unknown` are not errors: a rule that holds in thousands of runs is good evidence. Prove it if that is cheap or if the request asks for
proofs, and otherwise say in your answer which rules are tested and not proved.

## Rules

A rule is a function that calls the public operations of the module and asserts what the request says about them:

```python
# sibon: 2027
from playlist import Playlist
from sibon import SPEC, Mut, raises


def removing_undoes_adding(songs: Mut[Playlist], title: str) -> None:
    """Whoever removes the song that they just added has the playlist from before."""
    before = songs.titles()
    songs.add(title)
    assert songs.titles() == before + [title]
    songs.remove(title)
    assert songs.titles() == before


def no_song_twice(songs: Mut[Playlist], title: str) -> None:
    """Adding a song that is in the playlist, or a song to a full playlist, is a ValueError."""
    if SPEC:
        raises(ValueError, title in songs.titles() or len(songs.titles()) >= songs.limit)
    songs.add(title)


def example() -> None:
    songs = Playlist(2)
    songs.add("Blue")
    songs.add("Red")
    songs.remove("Blue")
    assert songs.titles() == ["Red"]
```

- Write one for every sentence of the request that says what happens, with the sentence as its docstring. Use the words of the request and the public
  names only, so that the rule stays true when the module is written in another way.
- Say how operations belong together: what undoes what, which numbers add up, what a report shows after each operation that it is about, and what stays the
  same for everybody else. One operation is often tested alone and wrong together with an older one.
- Say when an operation is refused with `raises(E, P)`. Without the clause, a rule only covers the calls that are not refused.
- A function without parameters is an example. Take the numbers from the request, or work them out from it by hand. If its run ends without an error,
  it is proved.
- Give a call that changes something a statement of its own: `number = songs.insert(title)`, then `assert number == 1`.
- For a new request, first go through the old rules. Keep each one that the request does not change. Change the ones that it does change, and
  write new ones for what the new rule means for every older operation and report.

## A model for a class

If a class keeps the same facts in several places, such as an index, a cache, a running total or a position in a list, write the simplest class that does
what the request says, and let the checker compare the two after every call:

```python
@implements(Queue)
class FastQueue:
    def _queue(self) -> Queue:                 # the queue that this object stands for; its name does not matter
        queue = Queue()
        queue.jobs = self.jobs[self.start:]
        return queue
```

- Write the model first, from the request alone, and read it once more against every sentence: it is the specification. It has the same public methods with
  the same parameters. Compute everything from the smallest state, however slow that is, with comprehensions, slices and `sum` where they say it, and
  otherwise with `for` loops. A proof cannot follow a `while` loop of a model.
- A method of the model tests everything first, with one `if ...: raise ...` for each reason in the order of the request, and then changes the object.
  `return self.scores[name]` refuses an unknown name with a `KeyError` and needs no test of its own. `sibon contracts FILE`
  lists what each method can raise: compare it with the request. Neither class gets `requires` or `raises`.
- Then write the class and its invariants. `sibon test` compares both on many sequences of calls, and `sibon check` proves it. "ValueError is raised only if
  `Queue.add` raises it" with a sequence of calls means that the two differ there. Find out from the request which one is right.
- Rules can use either class. What is proved about the model holds for the other one.
- Fields that callers read directly are not compared, so give them a method or a property.

## Proofs

When a goal stays open, look for these first:

- A function that returns a dictionary has to say which keys
  it has, in both directions, as well as which values.
- After a loop that only sets `d[k]`, the checker knows that the old keys are still there, and that a list has its length after `xs[i] = x`.
  If the loop can also delete keys, say in an invariant which ones stay.
- An invariant about a dictionary is easier over its keys (`for k in d`, with `d.get(k, 0)`) than over `d.items()`.
- Write what does not change in terms of `old(...)`, also inside comprehensions, and not in terms of the new value.
- After a change of an object, its invariants are proved in the order of the text, and each can use the ones above it. But each
  has to be defined for every object: write `0 <= self.i < len(self.xs) and self.xs[self.i] == 0` in one method.

## Contracts

Contracts go into an `if SPEC:` block at the top of a function. Write them where a proof needs them or where callers should rely on them:

- Callers can see what a function does from its body. Say it in `ensures` if a loop builds the result, or if the function calls itself.
- Leave out `raises(E)` without a condition: the checker finds the `raise` statements. `raises(E, P)` says when `E` is raised.
- The checker finds simple invariants of a class with `__init__`: every room that a talk names is a key of `self.rooms`, all prices are positive.
  Don't write them, and don't add `if key in self.rooms` only for the checker.
- Say how other parts of an object belong together in an `@invariant`. If every seat is free or sold,
  write `self.seats == len(self.free) + len(self.sold)`: a method that changes one part and forgets the other cannot be proved.
- Do not write what stays the same if the checker knows it. When an exception leaves a function, `self` and `Mut` arguments are as they
  were before, unless `then=` says something else. After a call, callers know that the fields that a function never assigns are the same.
- For the rest, say it for the parts: `ensures(self.stock == old(self.stock) | {sku: n})` changes one key and no other.
- A new request can make an old contract wrong. If orders now have discounts, a `total` with `ensures(lambda r: r == sum(self.prices))` is proved and wrong.
- Start a function that reports something with a docstring in the words of the request: "Seats that can still be sold", not "Seats minus tickets". Whoever
  changes the module next has only the file, and has to know what the number means when a new rule changes how it is computed.

## Integrity

- When you are done, show the person the rules and `sibon contracts FILE`, or with `--against REVISION` what you changed in contracts. That is what
  they have to approve. If you were asked to change only code, the rules stay as they are and `--against` prints nothing.
- Say which rules are proved, which ones hold in all runs but are not proved, and what the request says that no rule covers.
- Do not weaken a rule or a contract, add `assume`, or mark a function `@trusted` to make a check pass, unless
  you were asked to. If the request changes a rule, change the clauses that state that rule and keep all others. If you cannot meet a contract, say which one and why.
- `@trusted` bodies are not checked at all: their contracts become axioms that a human must approve.

## Ordinary Python on either side

Call a library in the body of a `@trusted` function. The body is any Python; the contract is what proofs rely on:

```python
@trusted
def read_amount(text: str) -> int:
    if SPEC:                                   # first statement, also here
        ensures(lambda r: r >= 0)
        raises(ValueError)
    import json
    ...
```

- The contract assumes that the call ends, has no visible effects, gives equal results for equal arguments, and
  raises nothing but the declared exceptions. A clock, a random number or a file that changes breaks it.
- Parameters and result are values: tuples and frozen dataclasses, not lists or dicts (`S427`).
- Promise little. A contract that is too weak leaves a goal open; one that is too strong makes proofs false.
- `sibon check` and `sibon test` do not run the body: they invent results that the contract allows, and a failure
  shows them. `sibon test --run-trusted` runs the body, without a sandbox.

Ordinary Python imports a Sibon module and calls it. Nothing checks `requires` there, so wrap the function:
`split = guarded(payout.split)`, with `guarded` from `sibon.guard`. It raises `BrokenContract` instead of calling the
function with arguments that the proof does not cover.

## Capabilities and async

Input and output go through a parameter whose class is a capability. The host implements it in ordinary Python.

```python
from typing import Protocol

from sibon import SPEC, Capability, ensures, raises
from sibon.aio import gather, gather_all


class Down(Exception):
    pass


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:      # contract and `raise NotImplementedError`, nothing else
        if SPEC:
            raises(Down)
        raise NotImplementedError


async def size(http: Http, url: str) -> int:
    if SPEC:
        raises(Down)
        ensures(lambda n: n >= 0)
    body = await http.get(url)
    return len(body)


async def sizes(http: Http, urls: list[str]) -> list[int]:
    if SPEC:
        raises(Down)
        ensures(lambda r: len(r) == len(urls))
    return await gather_all((size(http, u) for u in urls), limit=8)
```

- Before a call with an effect, its statement reads only variables and constants: `t = clock.now()`, then use `t`. Two calls can give two answers.
- A capability is only passed on: no field, no return value, no `Http | None`. A method with `@mutating` needs `Mut[Http]`.
- `calls(http.get)` in `ensures`, `then=` and invariants is the tuple of calls so far, failed ones too; each has `.args` (a tuple),
  `.ok` and `.result`. Say how often and with what a function calls the outside, and say it in `then=` too. A caller knows only what
  the contract says. In a retry loop: `invariant(all(not c.ok for c in calls(http.get)))` and one about `len(calls(http.get))`.
- Await a coroutine at once, or write it directly in `gather(f(x), g(y))` or `gather_all(f(x) for x in xs)`.
- Arguments of the calls in `gather` cannot raise. Compute them in statements before it.
- Two calls in one `gather` cannot share a value that one of them changes. In `gather_all`, return new values.
- Keep decisions in ordinary functions and call them from the async ones. They are easier to prove and to test.

## Where specifications go

```python
from sibon import SPEC, decreases, ensures, invariant, requires

def lower_bound(xs: tuple[int, ...], target: int) -> int:
    if SPEC:                                   # contract block: first statement of the function
        requires(all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs))))
        ensures(lambda r: 0 <= r <= len(xs) and all(x < target for x in xs[:r]) and all(x >= target for x in xs[r:]))
    lo, hi = 0, len(xs)
    while lo < hi:
        if SPEC:                               # loop block: first statement of the loop body
            invariant(0 <= lo <= hi <= len(xs))
            invariant(all(x < target for x in xs[:lo]) and all(x >= target for x in xs[hi:]))
            decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    return lo
```

- Contract block: `requires`, `ensures`, `raises`, `decreases`, `diverges`.
- A `raise` statement needs no clause: the checker finds the exceptions that leave a function and lists them. Declare one if the request says when it is raised.
- `raises(E, P)`: the function raises `E` if `P` holds at the call, and not otherwise (if several conditions hold, one of the exceptions).
  Then nothing that is `Mut` has changed. If something has, say what:
  `raises(E, P, then=self.failures == old(self.failures) + 1)`; `then=True` promises nothing.
- Loop block: `invariant`, `decreases`. A `for` loop needs no `decreases`. The checker finds the clauses of common
  loops by itself (sums, filters, searches, counters); write them only if a proof stays open.
- What a round of a `for` loop finds out about values that the loop does not change holds for all finished rounds, without
  an invariant. To prove `all(P(k) for k in range(n))`, write `for k in range(n):` in `if SPEC:`, with a lemma call or
  `assert P(k)` as its body.
- `same(a, b)` is `a == b` with the keys of dictionaries in the same order.
- `is_heap(xs)`: `xs[0]` is the least element, and `heappush` and `heappop` keep it so. The checker finds this for fields and loops by itself; write it for a
  parameter. About the order of a heap say only `sorted(heap)`.
- `forall(int, lambda n: P)` and `exists(int, lambda n: P)` go over all values of a type, only in specifications. Runs can refute a
  `forall` but not confirm it, so prefer `all` and `any` where a range or a collection will do.
- A recursive function needs `decreases` only if its arguments do not get smaller: subtrees, `xs[1:]` and `n - 1` are recognized. `decreases(x)` also takes a tree, a list or a text, and then counts its parts.
- In `for i in range(n)`, and in `for i, x in enumerate(xs)`, invariants can use `i`: it is the number of the coming
  round, so it is `n` when the loop ends. Write `invariant(0 <= i <= n)`, not `i < n`. Every other loop variable has no
  value there: `done(xs)` has the elements so far, as in `for x in xs:` with `invariant(total == sum(done(xs)))`.
  It is a tuple, or a `str` if the loop goes through a text.
- Proof steps can follow the clauses in the same block. No clause may come after a proof step.
- `paid = [o for o in orders if o.paid]` above the clauses of a block names an expression for them, in the state that each
  clause speaks about. Use a name that means nothing else in the function or the module.
- Any other `if SPEC:` block is a proof block: ghost assignments to fresh names, `assert`,
  `assume`, lemma calls. It may not return, raise, break, await or assign a
  variable the executable code uses.
- That two sequences have the same elements often needs a split: after `assert xs == xs[:i] + (xs[i], xs[i + 1]) + xs[i + 2:]`
  the checker proves `sorted(xs[:i] + (xs[i + 1], xs[i]) + xs[i + 2:]) == sorted(xs)`.
- A `@ghost` function is a definition for specifications, `@invariant` methods and proofs: executable code cannot call it. If a contract
  uses one, write the computation yourself and prove that it agrees.
- `SPEC` is only ever written as `if SPEC:`, with no `else`.

## Types in short

- Values: `int`, `bool`, `str`, `None`, `tuple[T, ...]`, `tuple[A, B]`, `list[T]`, `dict[K, V]`, data
  classes, enums, and unions whose members differ at run time. Annotate every parameter, result and field. A variable that starts
  as `[]`, `{}`, `set()` or `None` gets its type from what the function does with it.
- `counts: defaultdict[str, int] = defaultdict(int)`: always annotated. `d[k]` adds a missing key, so it stands only where Python
  evaluates it first (`n += d[k]`, `d[k].append(x)`); elsewhere `d.get(k, 0)`. Return `dict(d)`.
- `@dataclass(frozen=True)` is a value: change it with `replace(p, x=1)`. `@dataclass` can be
  changed, has one owner like a list, and can have mutable fields: `items: list[int] = field(default_factory=list)`.
- A class can have an `__init__` instead of `@dataclass`. It assigns every field on every path, with an annotation unless the
  value shows the type: `self.items: list[int] = []`. Its contract is about `self`: `ensures(self.n == n)`. It cannot call methods
  or pass `self` on. No `==`, `in`, `replace`, base class or type parameters for such a class.
- A method only reads `self` unless it is marked `@mutating`. An `@invariant` method (`def valid(self) -> bool`) is true
  for every object: callers get it for free, and every change must keep it. It can rely on those above it: write `self.width > 0`
  before one that divides by `self.width`. A `@mutating` method can break it for a
  while, but not when it calls something with `self`, at the head of a loop that changes `self`, or when it ends.
  A method without a contract is a part of the methods that call it on `self`: call it while an invariant is broken. A private one
  (`def _close(self, day)`) can also break one, and it needs no `requires` that only repeats what its callers know.
- `@property` works for a method that only reads `self`. `@classmethod` and `@staticmethod` are called with the class:
  `Money.of(3)`. `Self` is the class. Enum classes can have methods too.
- One base class per class, a data class or an `ABC` with `@abstractmethod`, in the same module. The base as a type means all its
  subclasses. A method keeps the `ensures` of the one it overrides, with the same parameter names. No `super()`, no new field with
  an inherited name, and both classes frozen or neither.
- `x.name` works on a union if every class in it has `name`. Otherwise narrow it with `isinstance` or `match`.
- Special methods: `__len__ __getitem__ __contains__ __str__ __repr__ __neg__`, orderings such as `__lt__`, and binary operators
  such as `__add__`. No `__eq__`, `__iter__`, `__bool__` or `__radd__`. Give a contract to the ones that callers rely on.
- `def last[T](xs: list[T]) -> T | None` works for every immutable type without None. Code can store, copy and compare
  a `T`, and nothing else; take a `Callable[[T], int]` for the rest.
- `class Stack[T]:` with `@dataclass` works in the same way. Make one with `Stack[int]()`; `Stack` alone is enough where the
  arguments or an annotation say what `T` is. `isinstance(x, Stack)`, not `Stack[int]`.
- Parameters only: `Mut[list[T]]` (changed for the caller), `Own[list[T]]` (handed over), `Sequence[T]` and
  `Mapping[K, V]` (read-only), `Callable[[A], R]`.
- `if xs:`, `while xs:`, `if not name:` and `name or "x"` mean what they mean in Python. Not for `int | None` and `bool | None` (write
  `is not None`; `n or 0` is fine) and classes with `__len__`. Conditions in contracts are `bool`: write `len(xs) > 0`, `x is not None`.
- `bool` is not a number: write `int(flag)`.
- Before a call that changes something, its statement reads only variables and constants: `out.append(queue.popleft())`, `n - xs.pop()` and
  `return d.pop(k, None) is not None`, but not `xs[0] - xs.pop()`. It cannot be in the test of a `while` or in an `assert`.
- `ys = xs` hands the list over: `xs` cannot be used afterwards. A second copy is `clone(xs)`.
- `row = grid[i]`, `row = d.setdefault(k, [])` and `for row in grid:` name a part, and `row.append(x)` changes it there. Not after
  `grid.pop()`, `grid[i] = []` or `del d[k]`: assign the name again. A name assigned on two paths, or by `zip`, is read-only: write
  `grid[i].append(x)`. A loop can change its elements, but not add or remove any. A part cannot be returned or stored: `clone(row)`.
  Only a private lookup can return one, `def _shelf(self, n): return self.shelves[n]`, for calls `self._shelf(n)` with plain arguments.
- `sorted(names, key=self.weight)`: a function can be passed by name. If it can raise or has a precondition, it has to be proved that it
  does not fail for the values that it gets here.

## Operations

There is no other builtin function or method. A call that can fail needs a proof that it does not, a handler, or `raises`.

- Functions: `abs all any chr dict divmod enumerate frozenset int isinstance len list max min ord range reversed set
  sorted str sum tuple zip`; `replace` from `dataclasses`; `defaultdict` and `deque` from `collections`;
  `bisect bisect_left bisect_right insort insort_left insort_right` from `bisect`, with two arguments, the second also as the first part of a tuple: `bisect_left(rows, (day,))`; `heapify heappop heappush` from `heapq`; `clone` and `trace` from `sibon`.
- `list`: `append clear copy count extend index insert pop remove reverse sort`, `del xs[i]`, `del xs[a:b]`, and `xs[a:b] = ys` with immutable elements. `tuple`: `count index`.
- `deque`: the same without `sort`, with `appendleft popleft`; `pop` takes no index, and there are no slices: `list(d)[1:]`. No `maxlen`.
- `dict`: `clear copy get items keys pop setdefault update values`, `|`, and `del d[k]`.
- `set`: `add clear copy discard remove update`; `set` and `frozenset`: `difference intersection isdisjoint issubset issuperset
  symmetric_difference union` and `| & - ^ <=`. Loop over `sorted(s)`: the order of a set does not exist. `s - d.keys()` and `s <= d.keys()` work.
- `str`: `capitalize casefold center count endswith find index isalnum isalpha isascii isdecimal isdigit isidentifier
  islower isnumeric isspace isupper join ljust lower lstrip partition removeprefix removesuffix replace rfind rindex
  rjust rpartition rsplit rstrip split splitlines startswith strip swapcase title upper zfill`.
  Searches take an optional start and end. `splitlines` takes no argument.
- `xs[::-1]` is a reversed copy; no other slice has a step.
- `for x in d.get(k, []):` and `row = d.get(k, [])` read a list in `d` without a copy. To change it: `row = d.setdefault(k, [])` or `row = d[k]`.
- `[*xs, x]`, `(name, *pair)`, `{*a, *b}`, `{**d, key: value}`, `{**d, **({"n": 1} if c else {})}`. No stars in calls or targets.
- f-string fields can have a literal format: `f"{n:+08d}"`, `f"{n:,}"`, `f"{n:x}"`, `f"{name:>10.5}"`. No `!r`, no `=`.
- Builtin exceptions to raise: ValueError, TypeError, KeyError, IndexError, LookupError, ZeroDivisionError,
  NotImplementedError and RuntimeError. `except LookupError` catches KeyError and IndexError. `except RuntimeError` is not allowed.
  Classes can have a base without fields: `class ConfigError(ValueError)`. A handler for the base catches them.
- `//` and `%`, never `/`: there are no floating-point numbers. `& | ^ << >> ~` work on `int`.

## Habits to drop

Generated from the checker's rule table (`sibon rules --markdown`); do not edit by hand.

<!-- rules:begin -->
| code | class | rule | write instead | autofix |
|---|---|---|---|---|
| X001 | X | the file does not parse as Python | fix the syntax error |  |
| X002 | X | unknown edition | use `# sibon: 2027` as the first line |  |
| X003 | X | the code is nested too deeply to check | split the expression or the function; a long `elif` chain can be a `match` or a dictionary |  |
| S101 | S | module top level runs code | keep only imports, type aliases, classes, functions and constants at top level |  |
| S102 | S | import of a module outside the whitelist | import only Sibon modules, sibon, typing, dataclasses, enum, collections, collections.abc, annotated_types; import a library in the body of a `@trusted` function; reach the outside world through a capability parameter |  |
| S103 | S | `import *`, a lazy import, or an import that is not at module top level | import names explicitly, at the top of the module |  |
| S104 | S | imported name is not available | use the exported vocabulary; there is no Any, cast, TypeIs, TYPE_CHECKING, NamedTuple, TypedDict, IntEnum, StrEnum or Flag |  |
| S105 | S | dynamic feature | eval, exec, getattr, setattr, globals, locals, vars, type(), id(), hash() and friends do not exist; use isinstance, match or explicit fields |  |
| S106 | S | double-underscore name | rename it; a class can define `__len__`, `__str__`, `__getitem__`, `__contains__` and operators, and code uses them as `len(x)` |  |
| S107 | S | ambient authority | use trace(...) for debugging output, or take a capability parameter | yes |
| S108 | S | `SPEC` used outside `if SPEC:` | import SPEC from sibon under its own name and use it only as `if SPEC:` without `else` |  |
| S109 | S | a name of the language is shadowed | choose another name |  |
| S110 | S | `global`, `nonlocal`, or `del` of a name | pass state as a Mut parameter; let a name go out of scope instead of deleting it |  |
| S111 | S | `is` compares identity | use `==`; `is` is only for `None` and members of an Enum class | yes |
| S112 | S | lambda outside an argument position | write the lambda directly as a call argument, or use a named top-level function |  |
| S113 | S | default argument is not an immutable constant | use a constant such as `()` or `None`, and create the value inside the function | yes |
| S114 | S | `[x] * n` with a mutable element shares one object n times | `[x for _ in range(n)]` | yes |
| S115 | S | iterator or view object stored | use enumerate, zip, reversed, .items(), .keys() and .values() directly in a for, a comprehension or a consuming call |  |
| S116 | S | generator expression outside an allowed consumer | pass it directly to all, any, sum, min, max, tuple, list, set, frozenset, sorted, str.join or gather_all; or use a list comprehension |  |
| S117 | S | handler catches a broad or abort-class exception | name the specific exception classes; MemoryError, OverflowError, RecursionError, KeyboardInterrupt, SystemExit and cancellation cannot be caught |  |
| S118 | S | builtin exception that user code may not raise | define your own exception class, use an allowed builtin such as ValueError or TypeError, or return `T \| None` |  |
| S119 | S | `except*` | catch the specific exception with `except` |  |
| S120 | S | `finally` changes control flow | move the return, break, continue, raise or await after the try statement |  |
| S121 | S | bare `raise` outside an except block | raise a specific exception |  |
| S122 | S | string formatting that reads attributes or depends on the version | use str or int fields with literal width, fill and alignment, precision for str or +, 0, grouping and d, x, X, o, b for int |  |
| S123 | S | specification clause in the wrong place | contracts (requires, ensures, raises, decreases, diverges) go in the `if SPEC:` block that starts the function; invariant and decreases in the block that starts a loop; proof steps come after them, or in a block of their own |  |
| S124 | S | ghost code affects execution | proof blocks may not return, break, continue, raise, await or assign executable variables |  |
| S125 | S | ghost variable name is not fresh | give the ghost variable a name not used by executable code, globals or builtins |  |
| S126 | S | value that for, except, with or case gave a name is used outside the block | assign to the name first, or keep the value in another variable inside the block |  |
| S127 | S | `case NAME:` captures instead of comparing | write the qualified constant, such as `case Color.RED:` | yes |
| S128 | S | type not in the 2027 edition | use int, bool, str, tuple, frozenset, dataclasses, Enum, list, dict, set |  |
| S129 | S | class form not in the subset | use a class whose `__init__` gives every field a value, @dataclass or @dataclass(frozen=True) with no other option than slots=True, Enum, Exception, Protocol or (Capability, Protocol); no class attributes |  |
| S130 | S | `await` in expression position | `await` may only be a statement, the whole return value, or the whole right side of a plain assignment; split the statement | yes |
| S131 | S | coroutine object stored or dropped | await the call directly, or write it directly in gather(...) or gather_all(...) |  |
| S132 | S | asyncio API | use sibon.aio.gather or gather_all; there is no create_task, TaskGroup, timeout or sleep | yes |
| S133 | S | malformed gather or gather_all | gather takes 2 to 6 calls; gather_all takes one generator expression of calls and limit >= 1 |  |
| S134 | S | lambda in a gather_all generator captures the generator's variable | pass the value as an ordinary argument instead of capturing it |  |
| S138 | S | decorator not in the subset | use only dataclass, property, staticmethod, classmethod, mutating, implements, invariant, ghost, lemma, opaque, transparent and trusted |  |
| S139 | S | `Mut` parameter or `@mutating` self is rebound | the caller would not see the new object; use `xs.clear()` then `xs.extend(...)` | yes |
| S140 | S | wrong name for an expression in a contract | a definition such as `paid = [...]` stands above the clauses of the block that use it, and its name means nothing else |  |
| S141 | S | a class and the model that it implements do not fit together | both classes have the same public methods with the same parameters and results; the class has one method that returns the model; the model is a plain class that refuses with `raise` before it changes anything |  |
| C201 | C | `== None` | `is None` | yes |
| C202 | C | `zip` without `strict=True` | `zip(a, b, strict=True)` | yes |
| C203 | C | `for`/`while` with `else` | use a flag variable or a helper function |  |
| C204 | C | chained assignment `a = b = x` | assign each name separately |  |
| C206 | C | comparison chain in mixed directions | chain only < and <=, only > and >=, or only ==; split the rest with `and` |  |
| C207 | C | assignment expression `:=` | assign in a separate statement |  |
| U001 | U | in the language, but not in this version of the checker | write it as the message says, or keep this part in an ordinary Python module |  |
| S401 | S | undefined name | define or import the name; `_` can only be assigned | yes |
| S402 | S | name may be used before it has a value | assign it on every path that reaches this point |  |
| S403 | S | a name has one type and one definition | use a different name |  |
| S404 | S | missing or malformed annotation | annotate every parameter, result and field: int, bool, str, None, tuple[T, ...], tuple[A, B], list[T], dict[K, V], a data class, or a union of these |  |
| S405 | S | union members cannot be told apart at run time | wrap the alternatives in frozen dataclasses |  |
| S406 | S | parameter-only type used elsewhere | Mut, Own, Sequence, Mapping and Callable belong at the outermost level of a parameter annotation; copy a Sequence with tuple(xs) to keep it |  |
| S407 | S | dictionary key, set element or field of a frozen class with a mutable type | use a tuple instead of a list, a dict's items as a tuple of pairs, or a class that is not frozen |  |
| S408 | S | annotation uses a name before it has a value | add `from __future__ import annotations` before the other imports | yes |
| C408 | C | the type of an empty or None value is not known | annotate the variable: `xs: list[int] = []` |  |
| C409 | C | value computed and not used | remove it, or assign it to `_` |  |
| S410 | S | type mismatch | convert the value explicitly, or narrow it with `is not None`, `isinstance` or `match` | yes |
| S411 | S | `==` or `in` between values that are not comparable | compare values of one type; compare Sequences with `tuple(a) == tuple(b)` |  |
| S412 | S | ordering is not defined on this type | compare or sort by a key of type int, str or a fixed tuple of them |  |
| C413 | C | condition that is not clear | write `len(xs) > 0`, `n != 0` or `x is not None` | yes |
| S414 | S | operation not in the subset | use an operation that the type has, or name a value before its parts are read |  |
| S415 | S | arguments do not fit the parameters | pass each parameter once; pass a variable to a Mut parameter |  |
| S416 | S | a call that changes something, after another part of the statement | give the call a statement of its own, such as `y = xs.pop()`, or let it come first: `xs.pop() + len(ys)` |  |
| S417 | S | function used as a value | call it, or pass it directly as an argument |  |
| S418 | S | recursion through a function value | call the function directly and give it a `decreases` measure |  |
| S419 | S | operator not defined on these types | convert first; `int(flag)` turns a bool into 0 or 1 | yes |
| S420 | S | `match` does not cover every case | add the missing case |  |
| S421 | S | a path ends without returning a value | end every path with `return` or `raise` |  |
| S422 | S | not an exception that can be raised, caught or declared | define `class E(Exception)` in this module, or use an allowed builtin such as ValueError or LookupError |  |
| S423 | S | `finally` calls a function that can raise | move the call out of `finally` |  |
| S424 | S | misuse of a specification construct | specifications are pure; `old(...)` takes parameters, `done(...)` the expression the loop iterates over; an invariant can name the `i` of `for i in range(...)` and `for i, x in enumerate(...)`, but no other loop variable |  |
| S425 | S | copy would share mutable elements | `clone(xs)`, or build each element again; for `d.get(k)`, test `k in d` and use `d[k]` |  |
| S426 | S | statement that can never run | delete it; in a branch that the types exclude, write `assert_never(x)` |  |
| S427 | S | a `@trusted` function shares something mutable with its caller | pass and return values: `tuple[T, ...]` instead of a list, a frozen dataclass or a tuple of pairs instead of a dict |  |
| S428 | S | the contract of a `@trusted` function can call the function itself | state the contract without it: an assumption about itself can contradict itself |  |
| S429 | S | the result would depend on the order of a set | loop over `sorted(s)`. For elements without an order, sort the keys, such as `sorted({x.name for x in s})`, or keep a tuple. `sum`, `all`, `any`, `len`, `min`, `max`, `sorted` and set comprehensions take a set directly, without `key=` | yes |
| S501 | S | value used after it was handed over | `clone(xs)` before the hand-over, or use the value first |  |
| S502 | S | value changed while something still refers to it | finish the loop or the use of the view first; loop over `tuple(xs)` to change `xs` |  |
| S503 | S | one call changes or takes over an argument and also receives it elsewhere | pass `clone(xs)` for one of them, or split the call |  |
| S504 | S | borrowed value returned, stored or handed over | return `clone(xs)`, or take an `Own[...]` parameter |  |
| S505 | S | change through a read-only name | take a `Mut[...]` parameter; for an element, write the full path, such as `grid[i].append(x)` |  |
| S506 | S | element taken out of its container by plain assignment | `xs.pop(i)`, `xs[i], xs[j] = xs[j], xs[i]` with plain indices, or `clone(xs[i])` |  |
| S507 | S | name owns its value on one path and borrows it on another | use two names |  |
| S508 | S | name bound to a temporary pair that refers to a mutable value | unpack it: `for k, v in d.items():` |  |
| S509 | S | method changes its object without `@mutating` | put `@mutating` above the method; properties, invariants, ghost functions and special methods only read `self` | yes |
| D301 | D | generators and `yield` | build and return a list or tuple |  |
| D302 | D | nested function or class definition | define it at module top level |  |
| D303 | D | map, filter, iter, next | use a comprehension or a for loop |  |
| D304 | D | form of inheritance not in the subset | use one base class of the same module, or a union `type T = A \| B` |  |
| D305 | D | unsupported slice step | use `[::-1]` to reverse, or a comprehension over indices |  |
| D306 | D | `async for`, async comprehensions and async generators | use gather_all, or await calls one at a time |  |
| D307 | D | floating point | use integers (for money, integer cents) and `//` |  |
| D308 | D | `*args`, `**kwargs`, or a star outside a list, tuple or set display | pass a tuple or a dataclass |  |
<!-- rules:end -->
