# Changelog

## 0.1.0 (not released yet)

The first version.

- The language: integers, booleans, strings, tuples, lists, dictionaries, sets, frozen and mutable data classes with
  invariants, enums, unions, exceptions, generic functions, functions as arguments, imports between modules.
- `adder check`: syntax, types and ownership, with rewrites; `--level L3` proves contracts with Z3.
- Counterexamples: a failed proof comes with a call that breaks the contract in CPython, if one is found.
- `adder test`, `adder fix`, `adder rules`, `adder skill`.
- `adder.guard.guarded` checks calls from ordinary Python, and `@trusted` functions call ordinary Python.
