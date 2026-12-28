# Soundness

`proved` should mean that the function does what its contract says for every argument that `requires` allows, in CPython.
This page lists what that rests on, how it is tested, and how it has failed.

## What a proof assumes

- **The checker and Z3 are correct.** Neither is verified. The checker does not produce proofs that another program could
  check.
- **Contracts of `@trusted` functions and of capabilities are true.** `adder check` lists each one and what relies on it.
- **`requires` holds.** Calls in Adder are checked. Calls from ordinary Python are not, unless they go through `guarded`.
- **Nobody changes Adder's objects from outside**, with `setattr` or from another thread for example.
- **There is enough memory and stack.** A proved function can still end with `MemoryError` or `RecursionError`, and with
  `OverflowError` for a sequence repeated more than 2**63 times.
- **The cache is yours.** `~/.cache/adder` holds the solver's answers, and whoever can write to it can make a function look
  proved. Run CI with `--no-cache`.

A proof also says nothing about a contract that is too weak or wrong. Read the contracts.

## How it is tested

- Each axiom given to Z3 is evaluated on random Python values.
- A second implementation of the language, an interpreter with value semantics, is compared with CPython on random
  programs.
- Proved functions are changed at random. If the changed function is still proved, it is run on random arguments, and any
  difference from its contract is a bug in the checker (`conformance/fuzz_proofs.py`).
- The fuzzers have to notice when a defect is planted in the checker.

## Bugs so far

These programs had false contracts that were accepted. None of them were released; they are here because they show where
the weak spots are. Most came from two stages that each expected the other to rule something out.

- Aliasing: a view of a list element passed next to an element that the call changes, a method of an element used the same
  way, and an index that the call itself changes.
- Exceptions: a handler that reads a value which the failed call had taken over.
- Types: unions such as `int | Annotated[int, Ge(5)]`, where the condition was assumed for every `int`, and fixed tuples
  where `tuple[T, ...]` with a condition was expected.
- Contracts: `requires(p.x is not None)` still gave `p.x` its type in `ensures`, after the function had set it to `None`.
- Quantifiers: a class invariant with `any(...)`, used for each result of `gather_all`, had its variable mixed up with the
  index of the result.
- Functions as values: methods that change their object, and keyword-only parameters.
- Async: a child of `gather` that raises, and arguments that differ between the children.
- Capabilities: calls through a second name were missing from `calls(...)`.
- Termination: a generic function that calls itself for another type was compared with the wrong measure.

If you find another one, please open an issue with the module and the call.
