# Changelog

## 0.2.0a1 (unreleased)

First public release.

- The language is described in the [reference](docs/reference.md). [Known limits](docs/limits.md) lists what is missing.
- `adder check` reports errors in syntax, types and ownership. With `--level L3` it also proves contracts, and shows a
  failing call for a contract that does not hold. `--suggest` looks for missing loop invariants.
- `adder test` runs functions on small and random arguments, and `adder fix` applies simple rewrites.
- `adder.guard.guarded` checks calls that come from ordinary Python.
- `adder skill` prints a guide for coding agents.
