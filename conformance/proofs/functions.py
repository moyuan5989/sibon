# sibon: 2027
"""Functions as values: every function is proved."""
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

from sibon import SPEC, Mut, decreases, done, ensures, invariant, raises, requires


@dataclass(frozen=True, slots=True)
class Job:
    name: str
    cost: int


@dataclass(frozen=True, slots=True)
class Scale:
    by: int

    def of(self, x: int) -> int:
        return x * self.by


def twice(f: Callable[[int], int], x: int) -> int:
    if SPEC:
        ensures(lambda r: r == f(f(x)))
    return f(f(x))


def add_two(x: int) -> int:
    if SPEC:
        ensures(lambda r: r == x + 2)
    return twice(lambda y: y + 1, x)


def shifted(by: int, x: int) -> int:
    if SPEC:
        ensures(lambda r: r == x + 2 * by)
    return twice(lambda y: y + by, x)


def mapped(f: Callable[[int], int], xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs))
        ensures(lambda r: all(r[i] == f(xs[i]) for i in range(len(xs))))
    return [f(x) for x in xs]


def doubled(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs))
        ensures(lambda r: all(r[i] == 2 * xs[i] for i in range(len(xs))))
    return mapped(lambda x: 2 * x, xs)


def by_cost(jobs: list[Job]) -> list[Job]:
    if SPEC:
        ensures(lambda r: len(r) == len(jobs))
        ensures(lambda r: all(r[i].cost <= r[j].cost for i in range(len(jobs)) for j in range(i, len(jobs))))
        ensures(lambda r: all(job in jobs for job in r))
    return sorted(jobs, key=lambda job: job.cost)


def cheapest(jobs: list[Job]) -> Job:
    if SPEC:
        requires(len(jobs) > 0)
        ensures(lambda r: r in jobs)
        ensures(lambda r: all(r.cost <= job.cost for job in jobs))
    return min(jobs, key=lambda job: job.cost)


def dearest_first(jobs: list[Job]) -> list[Job]:
    if SPEC:
        ensures(lambda r: all(r[i].cost >= r[j].cost for i in range(len(jobs)) for j in range(i, len(jobs))))
    return sorted(jobs, key=lambda job: job.cost, reverse=True)


def longest(words: list[str]) -> str:
    if SPEC:
        ensures(lambda r: all(len(word) <= len(r) for word in words))
    return max(words, key=len, default="")


def closer(target: int, a: int, b: int) -> int:
    if SPEC:
        ensures(lambda r: abs(r - target) <= abs(a - target))
        ensures(lambda r: abs(r - target) <= abs(b - target))
    return min(a, b, key=lambda x: abs(x - target))


def letters(s: str) -> list[str]:
    if SPEC:
        ensures(lambda r: len(r) == len(s))
    return sorted(s)


def ordered_pairs(ps: list[tuple[int, int]]) -> list[tuple[int, int]]:
    if SPEC:
        ensures(lambda r: all(r[i][0] <= r[j][0] for i in range(len(ps)) for j in range(i, len(ps))))
    return sorted(ps)


def count_where(test: Callable[[int], bool], xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: 0 <= r <= len(xs))
    count = 0
    for x in xs:
        if SPEC:
            invariant(0 <= count <= len(done(xs)))
        if test(x):
            count += 1
    return count


def applied(f: Callable[[int], int], x: int) -> int:
    if SPEC:
        ensures(lambda r: r == f(x))
    return f(x)


def negate(x: int) -> int:
    if SPEC:
        ensures(lambda r: r == -x)
    return -x


def reference(x: int) -> int:
    if SPEC:
        ensures(lambda r: r == -x)
    return applied(negate, x)


def method(s: Scale, x: int) -> int:
    if SPEC:
        ensures(lambda r: r == x * s.by)
    return applied(s.of, x)


def builtin(x: int) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
    return applied(abs, x)


def descending(xs: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(r[i] >= r[j] for i in range(len(xs)) for j in range(i, len(xs))))
    return sorted(xs, key=negate)


def flagged(xs: list[int], down: bool) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs))
        ensures(lambda r: down or all(r[i] <= r[j] for i in range(len(xs)) for j in range(i, len(xs))))
    return sorted(xs, reverse=down)


def arrange(xs: Mut[list[str]]) -> None:
    if SPEC:
        ensures(lambda r: all(len(xs[i]) <= len(xs[j]) for i in range(len(xs)) for j in range(i, len(xs))))
    xs.sort(key=len)


def folded(f: Callable[[int, int], int], xs: Sequence[int], start: int) -> int:
    if SPEC:
        decreases(len(xs))
    return start if len(xs) == 0 else folded(f, xs[1:], f(start, xs[0]))


def total(xs: list[int]) -> int:
    return folded(lambda a, b: a + b, xs, 0)


def guarded_key(xs: list[int]) -> int:
    if SPEC:
        raises(ValueError, len(xs) == 0)
    return min(xs, key=lambda x: (x % 2, x))


def best(prices: Mapping[str, int], names: list[str]) -> str:
    if SPEC:
        requires(all(n in prices for n in names))
        ensures(lambda r: all(prices[r] <= prices[n] for n in names))
    return min(names, key=lambda n: prices[n], default="")


def nested(rows: list[list[int]]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(rows))
    return [max(row, key=lambda x: x + len(rows), default=0) for row in rows]


def largest(a: tuple[int, str], b: tuple[int, str]) -> tuple[int, str]:
    if SPEC:
        ensures(lambda r: r[0] >= a[0] and r[0] >= b[0])
    return max(a, b)


def longest_first(names: list[str]) -> list[str]:
    if SPEC:
        ensures(lambda r: r == [n for _, n in sorted((-len(n), n) for n in names)])
    return sorted(names, key=lambda n: (-len(n), n))


def cheapest_first(prices: dict[str, int]) -> list[str]:
    if SPEC:
        ensures(lambda r: r == [n for _, n in sorted((price, n) for n, price in prices.items())])
    return sorted(prices, key=lambda n: (prices[n], n))


def last_places(ages: list[int]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == [i for _, i in sorted(((age, i) for i, age in enumerate(ages)), reverse=True)])
    return sorted(range(len(ages)), key=lambda i: (ages[i], i), reverse=True)


def first_shortest(names: list[str]) -> str:
    if SPEC:
        requires(len(names) > 0)
        ensures(lambda r: r == sorted(names, key=lambda n: len(n))[0])
    return min(names, key=lambda n: len(n))


def first_longest(names: list[str]) -> str:
    if SPEC:
        requires(len(names) > 0)
        ensures(lambda r: r == sorted(names, key=lambda n: len(n), reverse=True)[0])
    return max(names, key=lambda n: len(n))


def positive(x: int) -> int:
    if SPEC:
        raises(ValueError, x <= 0)
    if x <= 0:
        raise ValueError(x)
    return x


def even(x: int) -> int:
    if SPEC:
        requires(x % 2 == 0)
    return x // 2


def by_functions_that_can_fail(xs: list[int], order: list[int]) -> tuple[list[int], list[int], list[int]]:
    """Each of them works for the values that it gets here."""
    if SPEC:
        requires(all(x > 0 and x % 2 == 0 and x in order for x in xs))
        ensures(lambda r: len(r[0]) == len(r[1]) == len(r[2]) == len(xs))
    return sorted(xs, key=positive), sorted(xs, key=even), sorted(xs, key=order.index)
