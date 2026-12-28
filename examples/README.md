# Examples

Every function here is proved, except the ones that stand for the outside world. Check them with
`sibon check --level L3 examples`.

Start with these:

- [`search.py`](search.py): a loop with an invariant and a measure.
- [`limiter.py`](limiter.py): an object that changes, and a class invariant.
- [`reservations/`](reservations): a small application with stock, orders and a warehouse that can fail. `main.py` is the
  ordinary Python around it.

One topic each:

- Data: [`pricing.py`](pricing.py) and [`orders.py`](orders.py) (records, refined types, exceptions), [`tree.py`](tree.py)
  (recursive types), [`traffic.py`](traffic.py) (enums and `match`), [`leaderboard.py`](leaderboard.py) (strings and sorting)
- State: [`ledger.py`](ledger.py), [`inventory.py`](inventory.py), [`ownership.py`](ownership.py)
- Algorithms: [`graph.py`](graph.py) (a worklist that ends), [`lists.py`](lists.py) (generic functions)
- The outside world: [`tools.py`](tools.py), [`fanout.py`](fanout.py) (`async` and `gather`), [`interop/`](interop) (libraries
  and callers in ordinary Python)
- Several modules: [`shop/`](shop)
