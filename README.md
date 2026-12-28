# Adder

Adder is a subset of Python 3.15 whose programs can be proved correct automatically. You write ordinary functions with
contracts. The checker proves that every contract holds for all arguments, or shows a call that breaks it. The same file
runs unchanged on CPython, and any Python program can import it.

[中文说明](README.zh.md) · [Language reference](docs/reference.md) · [Known limits](docs/limits.md) · [Changelog](CHANGELOG.md)

This is an alpha of version 0.2. The language can still change, and the checker can still have mistakes, see
[what a proof rests on](#what-a-proof-rests-on).

## Quick start

Adder needs Python 3.15. It installs the Z3 solver as a dependency.

```sh
git clone <this repository> adder
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python ./adder
source .venv/bin/activate
```

Save this as `seats.py`. The first line makes it an Adder module:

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

Ask for a proof:

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

Nobody needs a row when there are no people. Change the last line to
`return (people + per_row - 1) // per_row`, and the proof goes through:

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 proved
```

This is not a test that passed: it covers every pair of integers that `requires` allows. An exception that the contract
does not declare counts as a failure too. Without `per_row > 0`, the checker reports the division by zero.

Use the function from ordinary Python. A proof only covers arguments that the contract allows, and `guarded` checks them:

```python
from adder.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

## What is in the language

Integers, booleans, strings, tuples, lists, dictionaries, sets, data classes, enums, unions with `match`, exceptions,
generic functions and data classes, functions as arguments, and modules. A program that passes `adder check` behaves the same in CPython and
in the model that proofs use. For that, some habits of Python are errors, each with a rewrite: two names for one list,
truth values of non-booleans, floating-point numbers.

[`examples/`](examples) has a short module for each part of the language. All of them are proved:

| file | shows |
|---|---|
| [`search.py`](examples/search.py) | loops: invariants and measures |
| [`pricing.py`](examples/pricing.py), [`orders.py`](examples/orders.py) | records, refined types, exceptions |
| [`limiter.py`](examples/limiter.py), [`ledger.py`](examples/ledger.py) | objects that change, and class invariants |
| [`inventory.py`](examples/inventory.py) | an object with a dictionary, and declared exceptions |
| [`graph.py`](examples/graph.py) | a worklist, sets, and a measure with two parts |
| [`tree.py`](examples/tree.py) | recursive data |
| [`lists.py`](examples/lists.py) | generic functions |
| [`traffic.py`](examples/traffic.py) | enums and exhaustive `match` |
| [`leaderboard.py`](examples/leaderboard.py) | texts, and sorting by a key |
| [`ownership.py`](examples/ownership.py) | who may change a list |
| [`tools.py`](examples/tools.py) | input and output through a capability |
| [`fanout.py`](examples/fanout.py) | `async`, `gather` and `gather_all` |
| [`shop/`](examples/shop) | a package of two modules |
| [`reservations/`](examples/reservations) | an application: stock, orders, a warehouse that fails, and its host in ordinary Python |
| [`interop/`](examples/interop) | libraries and ordinary Python around Adder code |

## Commands

| command | does |
|---|---|
| `adder check PATH` | checks syntax, types and ownership; takes well under a second for a file |
| `adder check --level L3 PATH` | also proves the contracts; `--fn NAME` for one function, `--suggest` to look for missing invariants, `--no-cache` to ask the solver everything again |
| `adder test PATH` | runs the functions on small and random arguments and checks their contracts |
| `adder fix PATH` | applies the mechanical rewrites; `--diff` only shows them |
| `adder rules CODE` | explains a rule |
| `adder skill` | prints the guide for coding agents |

`check` and `test` print JSON with `--json`. The exit code is 0 when there is nothing to report, 1 for a diagnostic or a
missing proof, 2 for a usage error, and 3 when the solver ran out of resources.

## Coding agents

The checker is made for a loop of writing, checking and repairing: errors name the rewrite, failed proofs come with a call
that fails, and the verdicts are JSON. Put the guide where your agent reads its instructions:

```sh
adder skill >> AGENTS.md
```

## What a proof rests on

- `requires`: callers in Adder are checked. Callers in ordinary Python are not, unless they use `guarded`.
- `@trusted` functions: their contracts are assumptions, and the checker lists them.
- The checker itself and Z3. The checker is not verified. It is tested by random programs that are run on CPython and
  compared with the model, and by random changes to proved programs.
- The cache in `~/.cache/adder`, which keeps the solver's answers. Use `--no-cache` in CI.
- Enough memory and stack: `MemoryError` and `RecursionError` are outside the model.

A function that is `proved` and does not do what its contract says is the most serious kind of bug here. Several were found
and fixed during development, and the changelog lists them. If you find one, please open an issue with the module and the
call.

## Development

```sh
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python -e . pytest pyright mypy
.venv/bin/python -m pytest
.venv/bin/python conformance/fuzz_proofs.py --seconds 60 --seed 1
```

`src/adder/` has the names that programs import, and `src/adder/tool/` the checker. `conformance/` has the corpora and the
fuzzers.

## License

Apache-2.0, see [`LICENSE`](LICENSE).
