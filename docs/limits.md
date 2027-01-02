# Known limits of version 0.2

A limit here means that something is not provable, not available or slow. If Sibon says `proved` for something that is
false, or a checked program behaves differently in CPython, that is a bug: please report it.

Sibon requires CPython 3.12 or newer. Use the same version to check and run a program.

## Not in this version

The checker reports these with `U001` and says what to write instead.

| missing | use |
|---|---|
| `with`, `async with` | keep resources in ordinary Python, and pass a capability in |
| implementing or wrapping a capability | implement it in ordinary Python |
| `Mut` and `Own` arguments, `gather` and `gather_all` inside `gather_all` | an async function that returns the new values, or that contains the inner `gather` |
| a generic class with a method that returns it for a larger type, such as `Seq[Pair[int, T]]` in `Seq[T]` | a function outside of the class |
| `Protocol` without `Capability`, generic methods, exception classes and capabilities, bounds other than `Hashable` | a `Callable` parameter, a union of data classes, a class for one type |
| `bytes`, `frozendict` | `tuple[int, ...]`, a tuple of pairs |
| `NewType` of other types than `int` and `str` | a frozen data class with one field |
| `prove`, `reveal`, `@opaque`, `diverges` | `assert`, lemmas |
| `@implements` for a class with a base, type parameters, async methods, `Mut` parameters or capabilities, or for a model that implements another one | contracts |
| `forall` and `exists` over a type parameter, in a class invariant, or for a type with a refinement | `all(...)` and `any(...)`, a condition in the claim |
| `Color(value)` | a function with a `match` |
| `@staticmethod` and `@classmethod` in generic classes | a function |
| `__init__` in a generic class or one with a base | `@dataclass` with `field(default_factory=...)`, and a function that checks the arguments |
| a base class in another module, generic or with `super()`, a subclass with both `__lt__` and `__gt__`, an exception class whose base has fields | a union, or a base in the same module; give a shared part a name of its own |
| `@trusted` methods | a `@trusted` function that takes the object |
| `@trusted` async functions | a capability with an `async` method |

There are no floating-point numbers, generators, nested functions, multiple inheritance or `*args`. That is a decision, not a gap.

## Not proved, although true

- **Loops.** The checker finds the invariants of common loops: sums, filters, searches, counters, and grouping by a key. Others
  need an `invariant`.
- **Classes.** The checker finds invariants about single keys and numbers. An `@invariant` has to say what depends on a condition, such as "every open
  order has stock", and how sums and lengths belong together. It finds none for data classes and generic classes.
- **Loops in models.** A `for` loop of a model is compared with a loop over the same elements, round by round, or with a comprehension or `sum` that means
  the same. If the other class goes through something else, the proof needs an invariant that says where it is. The result of a method whose model has a
  `while` loop, or a loop that changes the elements it goes over, is compared in runs, not in proofs.
- **Induction.** A claim about all lists of a recursive function often needs a lemma. The checker proves it by
  induction over `n - 1` and the parts of a tree; a lemma that needs another step has to call itself.
- **Products of variables.** The solver has no complete method for them. Split the claim with `assert`.
- **Texts.** Little is known about the results of `upper`, `title`, `isdigit` and the like, of `strip()`, `split()` and
  `splitlines()`, and of f-string fields with a format. The checker knows the length after `ljust` or `zfill`, and that the
  parts of `partition` make up the text.
- **`int(text)`** succeeds after `text.isdecimal()`, or after `text.isascii() and text.isdigit()`, if there are at most 4300
  characters. `isdigit` alone also accepts `"²"`, which `int` rejects. Other texts that Python accepts, such as `" -5 "`,
  need a handler for `ValueError`.
- **Sorting with a key** keeps the order of equal elements, but the checker does not know that.

## Not supported by the verifier

These follow the language rules, but `sibon check` reports them as `unsupported`.

- A refined type inside `Callable[...]`.
- `==` between values that contain dictionaries inside other containers.
- An invariant or a refined field in a class that contains itself.

A refined type inside a list, dict or set, such as `list[Annotated[int, Ge(0)]]`, is reported with `U001`. Use a tuple, or
write `all(x >= 0 for x in xs)` in the contract.

## Capabilities and async

- The contract of a capability is an assumption, also the claim that every call ends. `sibon check` lists the functions that
  rely on it. `guarded` checks the answers of a host, but not how long they take.
- A capability has no state in a proof. That a read gives what was written before cannot be said.
- `calls(c.m)` says what a function asked for, not what happened in the world: a call can fail after its effect.
- A contract cannot compare the order of calls of two methods. An `assert` between them can. Nothing is known about how many
  calls the children of `gather` make together if they share a capability.
- `calls`, `old`, `done`, `implies` and the clauses are words of the language. No function can have one of these names.
- `guarded` does not check contracts about calls. They are statements about proved code.
- Nothing is proved about cancellation, timeouts and the time a call takes.

## Ownership

- A mutable field cannot be handed over: `return self.items` is an error. Return `clone(self.items)`.
- A type parameter stands for immutable types without `None`.

## Running

- `sibon test --run-trusted` runs the bodies of trusted functions with your permissions. There is no sandbox.
- `guarded` checks all arguments, so it takes time proportional to their size.
- `--suggest` finds the usual invariants of simple loops. It rarely finds everything for nested loops, does not look into
  imported modules, and takes up to about half a minute for a function.
