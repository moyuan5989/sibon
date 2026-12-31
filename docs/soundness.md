# Soundness

`proved` should mean that the function does what its contract says for every argument that `requires` allows, in CPython.
This page lists the assumptions behind that, how the checker is tested, and where it has been wrong.

## What a proof assumes

- **The checker and Z3 are correct.** Neither is verified. The checker does not produce proofs that another program could
  check.
- **Contracts of `@trusted` functions and of capabilities are true.** `sibon check` lists each one and what relies on it.
- **Every `assume(...)` is true.** These are listed too.
- **The model of a class with `@implements` is right.** Only its behaviour is compared; the reference says what does not belong to it.
- **Arguments have the declared types, and `requires` holds.** Calls in Sibon are checked. Calls from ordinary Python are
  not, unless they go through `guarded`.
- **Nobody changes Sibon's objects from outside**, with `setattr` or from another thread for example.
- **There is enough memory and stack.** A proved function can still end with `MemoryError` or `RecursionError`, and with
  `OverflowError` where Python cannot store the result, such as `1 << 2**64` or a sequence repeated 2**63 times. `str(n)` and f-strings raise `ValueError` for integers of
  more than 4300 digits, unless the program lifts that limit with `sys.set_int_max_str_digits`.
- **One run is like the other.** A function without parameters can be proved by running it, on the Python that runs the checker.
- **The cache is yours.** `~/.cache/sibon` holds the solver's answers, and whoever can write to it can make a function look
  proved. Run CI with `--no-cache`.

A proof shows that the code meets its contract. Whether the contract says what you want is for you to read.

## How it is tested

- The axioms that describe Python's values to Z3 are evaluated on random values.
- An interpreter with value semantics is compared with CPython on random programs (`conformance/fuzz_values.py`).
- Proved functions are mutated. If a mutant is still proved, it is run on random arguments, and a run that breaks the
  contract is a bug in the checker (`conformance/fuzz_proofs.py`).
- Defects are planted in the checker, and the fuzzers have to find them.

## Known failures

`conformance/holes` has a small program for each case in which an earlier version of the rules or of the verifier was wrong.
The header of each file says what CPython returns, what the checker believed, and what was changed. The most recent ones:

- [V21](../conformance/holes/v21_narrowed_field_changes.py): after `requires(p.x is not None)`, `ensures` still treated
  `p.x` as not `None`, although the function had set it to `None`.
- [V22](../conformance/holes/v22_invariant_of_each_result.py): a class invariant with `any(...)` was used for each result of
  `gather_all`, and its variable was confused with the index of the result.
- [V23](../conformance/holes/v23_equation_of_another_function.py): an assignment such as `following = page + 1` in one
  function was a fact in the next function of the file, if that has variables with the same names.
- [V24](../conformance/holes/v24_recursion_in_a_default.py): a function that creates an object whose
  `default_factory` is the function itself never ends, but it was not treated as recursive.

They are part of the test suite.
