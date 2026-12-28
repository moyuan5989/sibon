# Changelog

## 0.2.0a1 (unreleased)

First public release.

- The language is described in the [reference](docs/reference.md). [Known limits](docs/limits.md) lists what is missing.
- `sibon check` reports errors in syntax, types and ownership. With `--level L3` it also tries to prove contracts, and
  shows a failing call if it finds one. `--suggest` looks for missing loop invariants.
- `sibon test` runs functions on small and random arguments, and `sibon fix` applies simple rewrites.
- `sibon.guard.guarded` checks calls that come from ordinary Python.
- `sibon skill` prints a guide for coding agents.
