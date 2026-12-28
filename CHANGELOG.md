# Changelog

## 0.2.0 (in development)

- Capabilities: `class Http(Capability, Protocol)` declares what the host implements. A function reaches the outside world
  only through such a parameter.
- `async def`, `await`, and `gather` and `gather_all` from `adder.aio`, with proofs that hold for every schedule.
- `calls(http.get)` in contracts and invariants: the calls of a method of a capability so far, with arguments, results and
  failures. A contract can say how often a function asks, with what, and that it reports success only after the answer.
- Generic data classes: `class Stack[T]`, with methods and invariants that are proved once for all types.
- An expression can get a name above the clauses that use it: `paid = [o for o in orders if o.paid]` in an `if SPEC:` block.
- A class invariant is part of the specification: it can use `@ghost` functions and `implies`, and executable code can no
  longer call it. `guarded` still checks it.
- `Literal` and `NewType`.
- `guarded` accepts async functions, and checks the answers of capabilities against their contracts.
- The checker proves more about sums and comprehensions: after a change of one element, if nothing was selected, over `zip`,
  and in an invariant that a change of another field leaves alone.
- The checker knows that `sum(1 for x in xs if p(x))`, `len([x for x in xs if p(x)])` and, for equality, `xs.count(k)` are the
  same number.
- The checker uses what a contract says about all keys of a dictionary for a single key. An object that did not change is
  equal to itself also if it contains dictionaries. Whether a function is proved depends less on the rest of the package.
- `field(default_factory=dict[str, int])`, with the type of the field. An undefined name is reported once.
- `examples/reservations`: an application with several modules and its host.
- `adder check --level L3` keeps the solver's answers in `~/.cache/adder`, so a second run asks only about what changed.
  `--no-cache` asks everything again.
- The license is Apache-2.0. `adder rules` and the JSON diagnostics no longer have a `design` field.
- Fixed: in a union such as `int | Annotated[int, Ge(5)]`, the condition was assumed for every `int`, so false contracts could
  be proved. Such unions are now rejected with `S405`.
- Fixed: more programs for which a false contract could be proved.
  - A generic function that calls itself for another type, where the measure of the call was compared with a different one.
    `decreases(x)` with `x: T` is now `S410`.
  - A view of an element (`row = grid[i]`) passed together with an element that the call changes (`grid[j]`). Now `S503`.
  - A method of an element as an argument (`grid[i].count`) beside an element that the call changes.
  - A method that changes its object, or a function with keyword-only parameters, as a function value. Now `S417`.
  - An index that the call itself changes, as in `f(p, rows[p.i])`.
  - A handler that reads a value which the failed call had taken over. Now `S501`.
  - A tuple of fixed length where `tuple[T, ...]` with a condition in `T` is expected, and conditions around `Literal`.
  - Fields of exceptions that do not conform to their annotations, and defaults that mean another field. Now `S403`.
  - `gather` and `gather_all`: a child that raises instead of returning, a target with the name of the iterable, and function
    arguments that differ between the calls.
- Fixed: `guarded` passed a call on without the default arguments of the capability's declaration, so an implementation with
  other defaults got other values than the ones in the proof.
- `adder check --level L3 --suggest` looks for missing invariants, measures and postconditions, and reports only clauses
  that the checker has proved.
- A capability is used only by the name of its parameter; it cannot be chosen with `a if c else b` or bound again.
- The checker proves sums and counts of repeated sequences: `sum((x,) * n) == x * n`.
- Fixed: a definition that uses a name defined below it is rejected with `S402`; before, importing the module failed. An
  annotation on `self`, and a method without a positional `self`, are rejected with `S404`.
- Fixed: bounds such as `Ge(-LOW)` with a constant, and a union with a type alias that refers to itself.
- `guarded` checks the arguments of an async function when it starts to run, the fields of exceptions that a host raises, and
  that a type parameter does not stand for both `bool` and `int`. `gather` no longer hides a `BrokenContract`.

## 0.1.0 (not released yet)

The first version.

- The language: integers, booleans, strings, tuples, lists, dictionaries, sets, frozen and mutable data classes with
  invariants, enums, unions, exceptions, generic functions, functions as arguments, imports between modules.
- `adder check`: syntax, types and ownership, with rewrites; `--level L3` proves contracts with Z3.
- Counterexamples: a failed proof comes with a call that breaks the contract in CPython, if one is found.
- `adder test`, `adder fix`, `adder rules`, `adder skill`.
- `adder.guard.guarded` checks calls from ordinary Python, and `@trusted` functions call ordinary Python.
