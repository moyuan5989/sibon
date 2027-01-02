# sibon: 2027
"""Dictionaries: every function is proved."""
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Annotated

from annotated_types import Ge

from sibon import SPEC, Mut, clone, decreases, done, ensures, implies, invariant, old, raises, requires


@dataclass(frozen=True, slots=True)
class Account:
    owner: str
    cents: Annotated[int, Ge(0)]


def total(balances: Mapping[str, int]) -> int:
    return sum(balances.values())


def transfer(balances: Mut[dict[str, int]], src: str, dst: str, amount: int) -> None:
    if SPEC:
        requires(amount > 0 and src != dst)
        raises(KeyError, src not in balances or dst not in balances)
        raises(ValueError, src in balances and balances[src] < amount)
        ensures(balances == old(balances) | {src: old(balances)[src] - amount, dst: old(balances)[dst] + amount})
        ensures(total(balances) == total(old(balances)))
    if balances[src] < amount:
        raise ValueError("insufficient funds")
    balances[dst] += amount
    balances[src] -= amount


def count_words(words: tuple[str, ...]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: all(r[w] == words.count(w) for w in r))
        ensures(lambda r: all(w in r for w in words))
        ensures(lambda r: sum(r.values()) == len(words))
    found: dict[str, int] = {}
    for word in words:
        if SPEC:
            invariant(all(found[w] == done(words).count(w) for w in found))
            invariant(all(w in found for w in done(words)))
            invariant(sum(found.values()) == len(done(words)))
        found[word] = found.get(word, 0) + 1
    return found


def shift_all(prices: Mapping[str, int], n: int) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: r == {k: v + n for k, v in prices.items()})
        ensures(lambda r: all(k in r and r[k] == prices[k] + n for k in prices))
        ensures(lambda r: len(r) == len(prices))
    shifted: dict[str, int] = {}
    for name, price in prices.items():
        if SPEC:
            invariant(shifted == {k: v + n for k, v in done(prices.items())})
            invariant(len(shifted) == len(done(prices.items())))
        shifted[name] = price + n
    return shifted


def take_out(stock: Mut[dict[str, int]], item: str) -> int:
    if SPEC:
        raises(KeyError, item not in stock)
        ensures(lambda r: r == old(stock)[item] and item not in stock)
        ensures(len(stock) == len(old(stock)) - 1)
        ensures(sum(stock.values()) == sum(old(stock).values()) - old(stock)[item])
        ensures(all(k in stock for k in old(stock) if k != item))
    return stock.pop(item)


def discard(stock: Mut[dict[str, int]], item: str) -> bool:
    if SPEC:
        ensures(lambda r: r == (item in old(stock)))
        ensures(item not in stock)
        ensures(implies(item not in old(stock), stock == old(stock)))
    found = stock.pop(item, None)
    return found is not None


def lookup(prices: Mapping[str, int], item: str) -> int | None:
    if SPEC:
        ensures(lambda r: (r is None) == (item not in prices))
        ensures(lambda r: r is None or r == prices[item])
    return prices.get(item)


def first_seen(xs: tuple[int, ...]) -> dict[int, int]:
    """The position at which each value occurs first."""
    if SPEC:
        ensures(lambda r: all(x in r for x in xs))
        ensures(lambda r: all(0 <= r[x] < len(xs) and xs[r[x]] == x for x in r))
    seen: dict[int, int] = {}
    for i, x in enumerate(xs):
        if SPEC:
            invariant(all(y in seen for _, y in done(enumerate(xs))))
            invariant(all(0 <= seen[y] < i and xs[seen[y]] == y for y in seen))
        if x not in seen:
            seen[x] = i
    return seen


def group(xs: tuple[int, ...]) -> dict[bool, list[int]]:
    if SPEC:
        ensures(lambda r: True in r and False in r)
        ensures(lambda r: len(r[True]) + len(r[False]) == len(xs))
        ensures(lambda r: all(x < 0 for x in r[True]))
    parts: dict[bool, list[int]] = {True: [], False: []}
    for x in xs:
        if SPEC:
            invariant(True in parts and False in parts)
            invariant(len(parts[True]) + len(parts[False]) == len(done(xs)))
            invariant(all(y < 0 for y in parts[True]))
        parts[x < 0].append(x)
    return parts


def open_account(accounts: Mut[dict[int, Account]], number: int, owner: str) -> None:
    if SPEC:
        requires(number not in accounts)
        ensures(accounts == old(accounts) | {number: Account(owner, 0)})
        ensures(all(accounts[k].cents >= 0 for k in accounts))
    accounts[number] = Account(owner, 0)


def owners(accounts: Mapping[int, Account]) -> list[str]:
    if SPEC:
        ensures(lambda r: len(r) == len(accounts))
        ensures(lambda r: all(accounts[k].owner in r for k in accounts))
    return [a.owner for a in accounts.values()]


def invert(d: Mapping[str, int]) -> dict[int, str]:
    if SPEC:
        ensures(lambda r: all(d[k] in r for k in d))
        ensures(lambda r: all(r[v] in d and d[r[v]] == v for v in r))
    return {v: k for k, v in d.items()}


def merge(a: Mapping[str, int], b: Mapping[str, int]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: all(k in r for k in a) and all(k in r for k in b))
        ensures(lambda r: all(k in a or k in b for k in r))
        ensures(lambda r: all(r[k] == (b[k] if k in b else a[k]) for k in r))
    result = dict(a)
    result.update(b)
    return result


def without_negative(d: Mapping[str, int]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: all(r[k] >= 0 and k in d for k in r))
        ensures(lambda r: all(k in r for k, v in d.items() if v >= 0))
    return {k: v for k, v in d.items() if v >= 0}


def smallest_key(d: Mapping[int, str]) -> int:
    if SPEC:
        raises(ValueError, len(d) == 0)
        ensures(lambda r: r in d and all(r <= k for k in d))
    return min(d)


def names_in_order(d: Mapping[str, int]) -> list[str]:
    if SPEC:
        ensures(lambda r: len(r) == len(d) and all(k in d for k in r))
        ensures(lambda r: all(r[i] <= r[j] for i in range(len(r)) for j in range(i, len(r))))
    return sorted(d)


def reset(d: Mut[dict[str, int]], keep: str) -> dict[str, int]:
    if SPEC:
        requires(keep in d)
        ensures(d == {keep: old(d)[keep]})
        ensures(lambda r: r == old(d))
    before = clone(d)
    value = d[keep]
    d.clear()
    d.setdefault(keep, value)
    d.setdefault(keep, value + 1)
    return before


def sum_by_hand(d: Mapping[str, int]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(d.values()))
    n = 0
    for v in d.values():
        if SPEC:
            invariant(n == sum(done(d.values())))
        n += v
    return n


def move_row(grid: Mut[dict[str, list[int]]], src: str, dst: str) -> None:
    """Two elements of one dictionary, with keys that are known to differ."""
    if SPEC:
        requires(src != dst)
        raises(KeyError, src not in grid or dst not in grid)
        ensures(grid[dst] == old(grid)[dst] + old(grid)[src])
        ensures(grid[src] == [])
    drain(grid[src], grid[dst])


def drain(src: Mut[list[int]], dst: Mut[list[int]]) -> None:
    if SPEC:
        ensures(src == [] and dst == old(dst) + old(src))
    dst.extend(src)
    src.clear()


def same_entries(a: Mapping[str, int], b: Mapping[str, int]) -> bool:
    """`==` on dictionaries ignores the order of the entries, and so do the sum and the length."""
    if SPEC:
        ensures(lambda r: r == (dict(a) == dict(b)))
        ensures(lambda r: implies(r, total(a) == total(b) and len(a) == len(b)))
    return all(k in b and b[k] == a[k] for k in a) and all(k in a for k in b)


def drop_until(d: Mut[dict[int, int]], n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(all(not (0 <= k < n) for k in d))
    i = 0
    while i < n:
        if SPEC:
            invariant(0 <= i <= n)
            invariant(all(not (0 <= k < i) for k in d))
            decreases(n - i)
        d.pop(i, 0)
        i += 1


def without(stock: dict[str, int], names: tuple[str, ...]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: all(k in r for k in stock))
        ensures(lambda r: all(n == (0 if k in names else stock.get(k, 0)) for k, n in r.items()))
    rest = clone(stock)
    for name in names:
        if SPEC:
            invariant(all(k in rest for k in stock))
            invariant(all(n == (0 if k in done(names) else stock.get(k, 0)) for k, n in rest.items()))
        rest[name] = 0
    return rest


def what_remains(stock: dict[str, int], names: tuple[str, ...], name: str) -> int:
    """The contract of the callee speaks of all keys, the claim of one."""
    if SPEC:
        ensures(lambda r: r == (stock[name] if name in stock and name not in names else 0))
    if name not in stock:
        return 0
    return without(stock, names)[name]


def added(a: Mapping[str, int], b: Mapping[str, int]) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: set(r) == set(a) | set(b))
        ensures(lambda r: all(r[k] == a.get(k, 0) + b.get(k, 0) for k in r))
    r = dict(a)
    for k, n in b.items():
        if SPEC:
            seen = {j for j, _ in done(b.items())}
            invariant(set(r) == set(a) | seen)
            invariant(all(r[j] == a.get(j, 0) + (b[j] if j in seen else 0) for j in r))
        r[k] = r.get(k, 0) + n
    return r


def forget(d: Mut[dict[str, int]], name: str) -> None:
    if SPEC:
        ensures(name not in d)
        ensures(all(k in d and d[k] == old(d)[k] for k in old(d) if k != name))
        raises(KeyError, name not in d)
    del d[name]


def record(counts: Mut[dict[str, int]], name: str) -> int:
    if SPEC:
        ensures(lambda r: counts[name] == r)
    counts[name] = counts.get(name, 0) + 1
    return counts[name]


def record_twice(counts: Mut[dict[str, int]], name: str) -> int:
    """`counts[name]` exists, because `record` promises something about it."""
    if SPEC:
        ensures(lambda r: counts[name] == r)
    record(counts, name)
    record(counts, name)
    return counts[name]


def same_keys(d: dict[str, int], e: dict[str, int]) -> None:
    if SPEC:
        ensures(implies(all(k in e for k in d) and all(k in d for k in e), sorted(d) == sorted(e)))


def days_with_talks(talks: dict[str, int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == sorted({day for day in talks.values() if day > 0}))
    days = {day: True for day in talks.values()}
    return [day for day in sorted(days) if day > 0]


def visits_of(days: dict[int, list[str]], day: int) -> int:
    """The value of `get` is a view of the dictionary."""
    if SPEC:
        ensures(lambda r: r == (len(days[day]) if day in days else 0))
    n = 0
    for _ in days.get(day, []):
        n += 1
    return n
