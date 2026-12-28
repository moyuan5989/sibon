# sibon: 2027
"""Tuples and lists: every function is proved."""
from sibon import SPEC, Mut, decreases, done, ensures, ghost, implies, invariant, lemma, old, raises, requires


def is_sorted(xs: tuple[int, ...]) -> bool:
    return all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))


def find(xs: tuple[int, ...], wanted: int) -> int | None:
    if SPEC:
        ensures(lambda r: implies(r is None, wanted not in xs))
        ensures(lambda r: r is None or (0 <= r < len(xs) and xs[r] == wanted))
    for i, x in enumerate(xs):
        if SPEC:
            invariant(all(xs[k] != wanted for k in range(i)))
        if x == wanted:
            return i
    return None


def index_of(xs: tuple[int, ...], wanted: int) -> int:
    if SPEC:
        ensures(lambda r: -1 <= r < len(xs))
        ensures(lambda r: implies(r >= 0, xs[r] == wanted))
    found = -1
    for i in range(len(xs)):
        if SPEC:
            invariant(-1 <= found < len(xs))
            invariant(implies(found >= 0, xs[found] == wanted))
        if xs[i] == wanted:
            found = i
            break
    return found


def largest(xs: tuple[int, ...]) -> int:
    if SPEC:
        requires(len(xs) > 0)
        ensures(lambda r: r in xs)
        ensures(lambda r: all(x <= r for x in xs))
    best = xs[0]
    for x in xs:
        if SPEC:
            invariant(best in xs)
            invariant(all(y <= best for y in done(xs)))
        if x > best:
            best = x
    return best


def total(xs: tuple[int, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(xs))
    acc = 0
    for x in xs:
        if SPEC:
            invariant(acc == sum(done(xs)))
        acc += x
    return acc


def doubled(xs: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: len(r) == len(xs))
        ensures(lambda r: all(r[i] == 2 * xs[i] for i in range(len(xs))))
    return [2 * x for x in xs]


def doubled_loop(xs: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == [2 * x for x in xs])
    out: list[int] = []
    for x in xs:
        if SPEC:
            invariant(out == [2 * y for y in done(xs)])
        out.append(2 * x)
    return out


def positives(xs: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(x > 0 for x in r))
        ensures(lambda r: len(r) <= len(xs))
    return [x for x in xs if x > 0]


def positives_loop(xs: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: r == [x for x in xs if x > 0])
    out: list[int] = []
    for x in xs:
        if SPEC:
            invariant(out == [y for y in done(xs) if y > 0])
        if x <= 0:
            continue
        out.append(x)
    return out


def push(xs: Mut[list[int]], x: int) -> None:
    if SPEC:
        ensures(len(xs) == len(old(xs)) + 1)
        ensures(xs[-1] == x)
        ensures(all(xs[i] == old(xs)[i] for i in range(len(old(xs)))))
    xs.append(x)


def push_twice(xs: Mut[list[int]], x: int) -> int:
    if SPEC:
        ensures(lambda r: r == len(xs) and r == len(old(xs)) + 2)
    push(xs, x)
    push(xs, x)
    return len(xs)


def take_last(xs: Mut[list[int]]) -> int:
    if SPEC:
        raises(IndexError, len(xs) == 0, then=lambda e: xs == old(xs))
        ensures(lambda r: old(xs) == xs + [r])
    return xs.pop()


def take_or(xs: Mut[list[int]], default: int) -> int:
    if SPEC:
        ensures(lambda r: r == (old(xs)[-1] if len(old(xs)) > 0 else default))
    try:
        return take_last(xs)
    except IndexError:
        return default


def swap(xs: Mut[list[int]], i: int, j: int) -> None:
    if SPEC:
        requires(0 <= i < len(xs) and 0 <= j < len(xs))
        ensures(xs[i] == old(xs)[j] and xs[j] == old(xs)[i])
        ensures(len(xs) == len(old(xs)))
        ensures(all(xs[k] == old(xs)[k] for k in range(len(xs)) if k != i and k != j))
    xs[i], xs[j] = xs[j], xs[i]


def fill(xs: Mut[list[int]], value: int) -> None:
    if SPEC:
        ensures(len(xs) == len(old(xs)))
        ensures(all(x == value for x in xs))
    for i in range(len(xs)):
        if SPEC:
            invariant(len(xs) == len(old(xs)))
            invariant(all(xs[k] == value for k in range(i)))
        xs[i] = value


def insertion_point(xs: tuple[int, ...], target: int) -> int:
    if SPEC:
        requires(is_sorted(xs))
        ensures(lambda r: 0 <= r <= len(xs))
        ensures(lambda r: all(x < target for x in xs[:r]))
        ensures(lambda r: all(x >= target for x in xs[r:]))
    low, high = 0, len(xs)
    while low < high:
        if SPEC:
            invariant(0 <= low <= high <= len(xs))
            invariant(all(x < target for x in xs[:low]))
            invariant(all(x >= target for x in xs[high:]))
            decreases(high - low)
        middle = (low + high) // 2
        if xs[middle] < target:
            low = middle + 1
        else:
            high = middle
    return low


def insert_at(xs: Mut[list[int]], i: int, x: int) -> None:
    if SPEC:
        requires(0 <= i <= len(xs))
        ensures(len(xs) == len(old(xs)) + 1)
        ensures(xs[i] == x)
        ensures(all(xs[k] == old(xs)[k] for k in range(i)))
    xs.insert(i, x)


def middle(xs: tuple[int, ...]) -> tuple[int, ...]:
    if SPEC:
        ensures(lambda r: len(r) == max(0, len(xs) - 2))
    return xs[1:-1]


def rotate(xs: tuple[int, ...], n: int) -> tuple[int, ...]:
    if SPEC:
        requires(0 <= n <= len(xs))
        ensures(lambda r: len(r) == len(xs))
        ensures(lambda r: sum(r) == sum(xs))
    return xs[n:] + xs[:n]


def dot(xs: tuple[int, ...], ys: tuple[int, ...]) -> int:
    if SPEC:
        requires(len(xs) == len(ys))
        requires(all(x >= 0 for x in xs) and all(y >= 0 for y in ys))
        ensures(lambda r: r >= 0)
    acc = 0
    for x, y in zip(xs, ys, strict=True):
        if SPEC:
            invariant(acc >= 0)
        acc += x * y
    return acc


def grid(rows: int, columns: int) -> list[list[int]]:
    if SPEC:
        requires(rows >= 0 and 0 <= columns < 1000)
        ensures(lambda r: len(r) == rows)
        ensures(lambda r: all(len(row) == columns for row in r))
    return [[0] * columns for _ in range(rows)]


def set_cell(cells: Mut[list[list[int]]], i: int, j: int, value: int) -> None:
    if SPEC:
        requires(0 <= i < len(cells) and 0 <= j < len(cells[i]))
        ensures(cells[i][j] == value)
        ensures(len(cells) == len(old(cells)))
    cells[i][j] = value


def remove_all(xs: Mut[list[int]]) -> int:
    if SPEC:
        ensures(lambda r: r == len(old(xs)) and len(xs) == 0)
    count = 0
    while len(xs) > 0:
        if SPEC:
            invariant(count + len(xs) == len(old(xs)))
            decreases(len(xs))
        xs.pop()
        count += 1
    return count


@ghost
def evens(xs: tuple[int, ...]) -> int:
    """How many even numbers there are, counted from the end."""
    if SPEC:
        decreases(len(xs))
    if len(xs) == 0:
        return 0
    return evens(xs[:-1]) + (1 if xs[-1] % 2 == 0 else 0)


@lemma
def evens_step(xs: tuple[int, ...], k: int) -> None:
    if SPEC:
        requires(0 <= k < len(xs))
        ensures(evens(xs[:k + 1]) == evens(xs[:k]) + (1 if xs[k] % 2 == 0 else 0))


def count_evens(xs: tuple[int, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == evens(xs))
    count = 0
    for i in range(len(xs)):
        if SPEC:
            invariant(0 <= i <= len(xs))
            invariant(count == evens(xs[:i]))
            evens_step(xs, i)
        if xs[i] % 2 == 0:
            count += 1
    return count


def slices(xs: tuple[int, ...], n: int) -> None:
    if SPEC:
        requires(0 <= n <= len(xs))
        m = n // 2
        assert xs[:n][:m] == xs[:m]
        assert xs[m:][n - m:] == xs[n:]
        assert xs[m:n][:n - m] == xs[m:n]
        assert xs[m:][:n - m] == xs[m:n]
        assert (xs + (n,))[:n] == xs[:n]
        assert (xs + (n,))[n:] == xs[n:] + (n,)
        assert (xs + xs)[n:] == xs[n:] + xs


def end_of_upper_half(xs: tuple[int, ...]) -> int:
    if SPEC:
        requires(len(xs) > 0)
        requires(all(xs[i] >= 0 for i in range(len(xs) // 2, len(xs))))
        ensures(lambda r: r >= 0)
    return xs[len(xs) - 1]


def largest_of_sorted_end(xs: tuple[int, ...], k: int) -> int:
    if SPEC:
        requires(0 < k <= len(xs))
        requires(all(xs[i] <= xs[j] for i in range(len(xs) - k, len(xs)) for j in range(i, len(xs))))
        ensures(lambda r: all(xs[i] <= r for i in range(len(xs) - k, len(xs))))
    return xs[len(xs) - 1]


def padded(xs: tuple[int, ...], n: int) -> tuple[int, ...]:
    if SPEC:
        requires(0 <= n < 1000)
        ensures(lambda r: len(r) == len(xs) + n)
        ensures(lambda r: all(r[i] == 0 for i in range(len(xs), len(r))))
    return xs + (0,) * n


def shares(amount: int, people: int) -> tuple[int, ...]:
    if SPEC:
        requires(amount >= 0 and people > 0)
        ensures(lambda r: len(r) == people and sum(r) == amount)
    share, rest = divmod(amount, people)
    return (share + 1,) * rest + (share,) * (people - rest)


def rounds(xs: tuple[int, ...], n: int) -> tuple[int, ...]:
    if SPEC:
        requires(0 <= n < 1000)
        ensures(lambda r: sum(r) == sum(xs) * n)
    return xs * n


def votes(yes: int, no: int) -> list[bool]:
    if SPEC:
        requires(0 <= yes < 1000 and 0 <= no < 1000)
        ensures(lambda r: r.count(True) == yes and r.count(False) == no)
    return [True] * yes + [False] * no


def how_many(xs: tuple[int, ...], least: int) -> int:
    if SPEC:
        ensures(lambda r: r == len([x for x in xs if x >= least]) and 0 <= r <= len(xs))
    return sum(1 for x in xs if x >= least)


def occurrences(xs: tuple[int, ...], wanted: int) -> int:
    if SPEC:
        ensures(lambda r: r == xs.count(wanted))
    return sum(1 for x in xs if x == wanted)


def late_fee(days: tuple[int, ...], fee: int) -> int:
    if SPEC:
        requires(0 <= fee < 1000)
        ensures(lambda r: r == fee * len([d for d in days if d > 30]))
    late = 0
    for d in days:
        if SPEC:
            invariant(late == sum(1 for e in done(days) if e > 30))
        if d > 30:
            late += 1
    return late * fee


def position(xs: tuple[str, ...], x: str) -> int:
    if SPEC:
        ensures(lambda r: xs[r] == x and x not in xs[:r] if x in xs else r == -1)
    return xs.index(x) if x in xs else -1


def without_first(xs: Mut[list[int]], x: int) -> None:
    if SPEC:
        ensures(xs.count(x) == old(xs).count(x) - 1)
        ensures(all(xs.count(y) == old(xs).count(y) for y in xs if y != x))
        ensures(len(xs) == len(old(xs)) - 1 and sum(xs) == sum(old(xs)) - x)
        raises(ValueError, x not in xs)
    xs.remove(x)


def cut(xs: Mut[list[int]], i: int) -> None:
    if SPEC:
        requires(0 <= i < len(xs))
        ensures(xs == old(xs)[:i] + old(xs)[i + 1:])
    del xs[i]


def trimmed(xs: Mut[list[int]]) -> None:
    if SPEC:
        requires(len(xs) >= 2)
        ensures(xs == old(xs)[1:-1])
    del xs[0], xs[-1]
