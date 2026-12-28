# Adder

Adder is a subset of Python with a verifier. You write ordinary functions and state what they guarantee. `adder check`
then proves it for every input, or shows you a call that breaks it. The code is still Python: it runs on CPython without
a build step, and the rest of your program imports it like any other module.

Here is a function with a mistake in it. The first line of the file marks it as Adder:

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

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

It returns a row for nobody, and one too many whenever the last row is full. With
`return (people + per_row - 1) // per_row` it goes through:

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 proved
```

[Language reference](docs/reference.md) | [Examples](examples/README.md) | [Known limits](docs/limits.md) |
[Soundness](docs/soundness.md) | [中文](README.zh.md)

> [!WARNING]
> Adder is an alpha. The language will change, nobody has used it in production, and the verifier has had bugs that let
> false contracts through. Don't rely on it for anything critical yet.

## Installation

You need Python 3.15. Adder is not on PyPI yet, so install it from a checkout:

```sh
git clone <this repository> adder
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python ./adder
source .venv/bin/activate
```

This also installs the Z3 solver.

## Calling it from Python

`SPEC` is false at run time, so contracts cost next to nothing. It also means that nobody checks `requires` when ordinary
Python calls a proved function. `guarded` does that at the boundary:

```python
from adder.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

In the other direction, Adder code reaches the network, the clock or a library through a parameter whose interface has a
contract. See [`tools.py`](examples/tools.py) and [`reservations/`](examples/reservations).

## What you can write

Integers, strings, tuples, lists, dictionaries, sets, data classes with invariants, enums, `match`, exceptions, generics,
functions as arguments, `async` with `gather`, and packages of several modules.

There are no floats, generators, `*args` or inheritance. A list or an object has one owner, so two names can't refer to
the same list; proofs depend on it, and it is the rule that takes the most getting used to. Errors say how to
rewrite the code, and `adder fix` applies the simple rewrites.

Most of the work is in loops. The verifier needs an invariant for each loop that matters to a contract. For common loops
`adder check --level L3 --suggest` finds it.

If a coding agent writes the code, give it the guide that `adder skill` prints. `check` and `test` can print JSON.

## Other tools

- [CrossHair](https://github.com/pschanely/CrossHair) looks for counterexamples in ordinary Python. If you have existing
  code to check, start there. It covers far more of Python, but not finding a counterexample is usually not a proof.
- [Nagini](https://github.com/marcoeilers/nagini) proves properties of statically typed Python with the Viper verifier,
  using permissions to describe who can access which object.
- [Dafny](https://github.com/dafny-lang/dafny) is a language of its own that compiles to Python and others. It is much
  more mature, and can state and prove more.

Adder gives up parts of Python so that contracts don't have to talk about permissions or aliasing.

## Development

```sh
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python -e . pytest pyright mypy
.venv/bin/python -m pytest
```

The checker is in `src/adder/tool/`. `conformance/` has the programs it is tested with and the fuzzers.

If something is `proved` and does not hold in CPython, please open an issue with the module and the call. Those bugs come
before everything else.

## Acknowledgments

Contracts, ghost code and lemmas follow Dafny. Ownership follows the mutable value semantics of Swift and Hylo. The way
queries are kept small comes from Verus. [Z3](https://github.com/Z3Prover/z3) does the hard part.

## License

[Apache-2.0](LICENSE)
