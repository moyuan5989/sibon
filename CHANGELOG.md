# Changelog

## 0.2.0 (in development)

- Capabilities: `class Http(Capability, Protocol)` declares what the host implements. A function reaches the outside world
  only through such a parameter.
- `async def`, `await`, and `gather` and `gather_all` from `adder.aio`, with proofs that hold for every schedule.
- `Literal` and `NewType`.
- `guarded` accepts async functions, and checks the answers of capabilities against their contracts.
- Fixed: in a union such as `int | Annotated[int, Ge(5)]`, the condition was assumed for every `int`, so false contracts could
  be proved. Such unions are now rejected with `S405`.

## 0.1.0 (not released yet)

The first version.

- The language: integers, booleans, strings, tuples, lists, dictionaries, sets, frozen and mutable data classes with
  invariants, enums, unions, exceptions, generic functions, functions as arguments, imports between modules.
- `adder check`: syntax, types and ownership, with rewrites; `--level L3` proves contracts with Z3.
- Counterexamples: a failed proof comes with a call that breaks the contract in CPython, if one is found.
- `adder test`, `adder fix`, `adder rules`, `adder skill`.
- `adder.guard.guarded` checks calls from ordinary Python, and `@trusted` functions call ordinary Python.
