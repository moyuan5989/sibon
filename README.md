# Sibon

**Python you can prove.** Write contracts, let Z3 do the proofs, run the same file on CPython.

Sibon checks functions written in a subset of Python. You say which inputs a function accepts and what must be true of
its result. `sibon check` then tries to prove that this holds for every allowed input, and if it doesn't, Sibon can
usually show you a call that fails.

The files are ordinary Python. There is no build step, and the rest of your code can import them.

[Installation](#installation) | [Reference](https://github.com/moyuan5989/sibon/blob/main/docs/reference.md) | [Examples](https://github.com/moyuan5989/sibon/blob/main/examples/README.md) |
[Limits](https://github.com/moyuan5989/sibon/blob/main/docs/limits.md) | [Soundness](https://github.com/moyuan5989/sibon/blob/main/docs/soundness.md) | [中文](https://github.com/moyuan5989/sibon/blob/main/README.zh.md)

## Example

How many rows of seats do you need for a group of people? This is `seats.py`:

```python
# sibon: 2027
from sibon import SPEC, ensures, requires


def rows_needed(people: int, per_row: int) -> int:
    """The smallest number of rows in which everybody has a seat."""
    if SPEC:
        requires(people >= 0 and per_row > 0)
        ensures(lambda r: r * per_row >= people)
        ensures(lambda r: (r - 1) * per_row < people)
    return people // per_row + 1
```

The first line tells Sibon to check the file. The two `ensures` clauses say that everyone gets a seat and that one fewer
row wouldn't be enough. The function breaks the second promise:

```console
$ sibon check seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

It always adds a row, even if the last one is exactly full. Change the return statement to
`return (people + per_row - 1) // per_row` and Sibon proves both:

```console
$ sibon check seats.py
0 diagnostics in 1 file; functions: 1 proved
```

The proof covers every pair of integers that `requires` allows.

If Sibon can neither prove a clause nor find a counterexample, it reports `unproved`. You may need to add a loop
invariant, an assertion or a lemma.

## Installation

You need Python 3.12 or newer:

```sh
pip install --pre sibon
```

On Linux with an ARM processor, the package of the Z3 solver needs glibc 2.38 or newer (Debian 13, Ubuntu 24.04).

Sibon is experimental. The language will change between versions, and the verifier has accepted false contracts in the
past. [Soundness](https://github.com/moyuan5989/sibon/blob/main/docs/soundness.md) lists what a proof depends on. Don't rely on Sibon for critical code yet.

## Calling it from Python

CPython skips the `if SPEC:` blocks, so a direct call doesn't check `requires`. Use `guarded` if you want that:

```python
from sibon.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

Sibon code can't open files or sockets itself. Pass services as arguments and write their contracts on the interface, as
in [`examples/reservations`](https://github.com/moyuan5989/sibon/tree/main/examples/reservations). To call a library, wrap it in a function marked `@trusted`, as in
[`examples/interop`](https://github.com/moyuan5989/sibon/tree/main/examples/interop).

## The language

Sibon supports integers, strings, the built-in containers, classes with invariants, enums, `match`, exceptions and
generics. You can pass functions as arguments, use `gather` with `async` functions, and split a package into modules.

There are no floats, generators or `*args`.

The rule that will surprise you is ownership. After `ys = xs`, the list belongs to `ys` and you can't use `xs` any more.
Without this rule, a change through one name could break what was proved about another. When you break it, `sibon check`
suggests a rewrite, and `sibon fix` can apply some of them for you.

You don't have to write clauses for common loops. Sibon finds the invariants of sums, searches, filters and counters by
itself, and `sibon check --suggest` prints them. Other loops need an `invariant`.

If you work with a coding agent, `sibon skill` prints a guide to the language for it.

## Related tools

- [CrossHair](https://github.com/pschanely/CrossHair) runs ordinary Python functions on symbolic inputs and looks for
  counterexamples. It's a better fit for existing code, because you can leave the code as it is.
- [Nagini](https://github.com/marcoeilers/nagini) verifies statically typed Python with Viper. Its contracts say who may
  access which part of the heap, where Sibon relies on ownership.
- [Dafny](https://github.com/dafny-lang/dafny) is a language designed for verification. It compiles to Python and
  several other languages.

Sibon borrows contracts, ghost functions and lemmas from Dafny, and ownership from Swift and Hylo. It uses
[Z3](https://github.com/Z3Prover/z3) to prove contracts.

## Development

```sh
uv pip install -e . pytest pyright mypy
python -m pytest
```

The checker is in `src/sibon/tool`. The fuzzers, and the programs they start from, are in `conformance`.

Bug reports are welcome. We especially want to hear about functions that Sibon marks `proved` but that break their
contracts in CPython. Please include the module and the call.

## License

[Apache-2.0](https://github.com/moyuan5989/sibon/blob/main/LICENSE)
