# Adder

Adder is a verifier for a subset of Python. You write typed functions with preconditions and postconditions, and
`adder check` tries to prove them for all inputs. Adder modules are ordinary Python files: CPython runs them as they are,
and other Python code can import them.

[Reference](docs/reference.md) | [Examples](examples/README.md) | [Limits](docs/limits.md) |
[Soundness](docs/soundness.md) | [Changelog](CHANGELOG.md) | [中文](README.zh.md)

**Status: experimental.** The language will change between versions. The verifier has accepted false contracts before (see
[Soundness](docs/soundness.md)), so do not rely on it for critical code.

## Installation

Adder needs Python 3.15 and is not on PyPI yet. In a checkout of this repository:

```sh
uv venv --python 3.15
source .venv/bin/activate
uv pip install .
```

## Example

Save this as `seats.py`. The first line marks an Adder module.

```python
# adder: 2027
from adder import SPEC, ensures, requires


def rows_needed(people: int, per_row: int) -> int:
    """The smallest number of rows in which everybody has a seat."""
    if SPEC:
        requires(people >= 0 and per_row > 0)
        ensures(lambda r: r * per_row >= people)
        ensures(lambda r: (r - 1) * per_row < people)
    return people // per_row + 1
```

The two `ensures` clauses say that everybody has a seat, and that one row less would not be enough. The second one is
wrong:

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

`people // per_row + 1` is one too many whenever `people` is a multiple of `per_row`. With
`return (people + per_row - 1) // per_row`, both are proved:

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 proved
```

This holds for all integers that `requires` allows. Not every check ends this clearly. If Adder finds neither a proof nor
a counterexample, it reports the clause as `unproved`, and you add a loop invariant, an assertion or a lemma.

## Calling Adder code from Python

CPython skips the `if SPEC:` blocks, so a direct call does not check `requires`. `guarded` does:

```python
from adder.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

Adder code cannot open files or sockets itself. Services come in as parameters whose interface has a contract, and library
functions are wrapped with `@trusted`. [`examples/interop`](examples/interop) and
[`examples/reservations`](examples/reservations) show both.

## The language

Supported are integers, strings, the built-in containers, data classes with invariants, enums, `match`, exceptions,
generics, functions as arguments, `async` functions with `gather`, and packages of several modules.

There are no floats, generators, `*args` or inheritance. Every mutable value has one owner: after `ys = xs`, the list
belongs to `ys`, and `xs` can no longer be used. Proofs depend on this rule. `adder check` reports violations with a
suggested rewrite, and `adder fix` applies the mechanical ones.

Loops usually need an invariant. `adder check --level L3 --suggest` proposes invariants for common loops and prints only
those that it could prove.

`adder skill` prints a guide to the language for coding agents.

## Related tools

- [CrossHair](https://github.com/pschanely/CrossHair) runs ordinary Python functions on symbolic inputs to find
  counterexamples. For existing code it is the better fit, because the code does not have to change.
- [Nagini](https://github.com/marcoeilers/nagini) verifies statically typed Python with Viper. Contracts state
  permissions for the heap; Adder has ownership rules instead.
- [Dafny](https://github.com/dafny-lang/dafny) is a language designed for verification that compiles to Python, among
  others. Adder's contracts, ghost functions and lemmas follow it.

Adder's ownership rules come from the mutable value semantics of Swift and Hylo. Proofs are done with
[Z3](https://github.com/Z3Prover/z3).

## Development

```sh
uv pip install -e . pytest pyright mypy
python -m pytest
```

The checker is in `src/adder/tool`. `conformance` contains programs with known verdicts and the fuzzers.

Bug reports are welcome. The most important ones are functions that are reported as `proved` and break their contract in
CPython. Please include the module and the call.

## License

[Apache-2.0](LICENSE)
