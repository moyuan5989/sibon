# sibon: 2027
"""Loops whose invariants name the loop counter, and sorting: every function is proved."""
from sibon import SPEC, Mut, decreases, done, ensures, implies, invariant, lemma, old, requires


def distance(a: int, b: int) -> int:
    if SPEC:
        ensures(lambda r: r == max(b - a, 0))
    n = 0
    for i in range(a, b):
        if SPEC:
            invariant(n == i - a and i <= max(a, b))
        n += 1
    return n


def last_number(xs: tuple[int, ...], start: int) -> int:
    if SPEC:
        ensures(lambda r: r == len(xs) + start)
    n = start
    for i, x in enumerate(xs, start):
        if SPEC:
            invariant(n == i and start <= i <= start + len(xs))
        if x == 3:
            n = i + 1
            continue
        n += 1
    return n


def product(n: int, m: int) -> int:
    if SPEC:
        requires(n >= 0 and m >= 0)
        ensures(lambda r: r == n * m)
    total = 0
    for i in range(n):
        if SPEC:
            invariant(total == i * m)
        for j in range(m):
            if SPEC:
                invariant(total == i * m + j)
            total += 1
    return total


def bubble_sort(v: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(r[i] <= r[j] for i in range(len(r)) for j in range(i, len(r))))
        ensures(lambda r: sorted(r) == sorted(v))
    xs = list(v)
    n = len(xs)
    for end in range(n):
        if SPEC:
            invariant(len(xs) == n and sorted(xs) == sorted(v))
            invariant(all(xs[i] <= xs[j] for j in range(n - end, n) for i in range(j)))
        for i in range(n - end - 1):
            if SPEC:
                invariant(len(xs) == n and sorted(xs) == sorted(v))
                invariant(all(xs[a] <= xs[j] for j in range(n - end, n) for a in range(j)))
                invariant(all(xs[a] <= xs[i] for a in range(i)))
            if xs[i] > xs[i + 1]:
                xs[i], xs[i + 1] = xs[i + 1], xs[i]
    return xs


def unique(s: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(r[i] < r[j] for i in range(len(r)) for j in range(i + 1, len(r))))
        ensures(lambda r: all(x in s for x in r) and all(x in r for x in s))
    ordered = sorted(s)
    out: list[int] = []
    for x in ordered:
        if SPEC:
            invariant(all(out[i] < out[j] for i in range(len(out)) for j in range(i + 1, len(out))))
            invariant(all(y in out for y in done(ordered)) and all(y in done(ordered) for y in out))
        if len(out) == 0 or out[-1] != x:
            out.append(x)
    return out


def pluck(nodes: tuple[int, ...]) -> list[int]:
    if SPEC:
        requires(all(x >= 0 for x in nodes))
        ensures(lambda r: len(r) == 0 or len(r) == 2)
        ensures(lambda r: implies(len(r) == 2, 0 <= r[1] < len(nodes) and nodes[r[1]] == r[0]))
        ensures(lambda r: implies(len(r) == 2, r[0] % 2 == 0))
        ensures(lambda r: implies(len(r) == 2, all(implies(x % 2 == 0, r[0] <= x) for x in nodes)))
        ensures(lambda r: implies(len(r) == 2, all(nodes[i] % 2 != 0 or nodes[i] > r[0] for i in range(r[1]))))
        ensures(lambda r: implies(len(r) == 0, all(x % 2 != 0 for x in nodes)))
    best = -1
    for i in range(len(nodes)):
        if SPEC:
            invariant(-1 <= best < i)
            invariant(implies(best == -1, all(nodes[j] % 2 != 0 for j in range(i))))
            invariant(implies(best >= 0, nodes[best] % 2 == 0))
            invariant(implies(best >= 0, all(implies(nodes[j] % 2 == 0, nodes[best] <= nodes[j]) for j in range(i))))
            invariant(implies(best >= 0, all(nodes[j] % 2 != 0 or nodes[j] > nodes[best] for j in range(best))))
        if nodes[i] % 2 == 0 and (best == -1 or nodes[i] < nodes[best]):
            best = i
    return [] if best == -1 else [nodes[best], best]


def vowels(text: str) -> int:
    if SPEC:
        ensures(lambda r: r == sum(1 for c in text if c in "aeiou"))
    count = 0
    for i, c in enumerate(text):
        if SPEC:
            invariant(count == sum(1 for d in text[:i] if d in "aeiou"))
        if c in "aeiou":
            count += 1
    return count


def counted(text: str) -> dict[str, int]:
    if SPEC:
        ensures(lambda r: all(c in r and r[c] == ord(c) for c in text))
    codes: dict[str, int] = {}
    for i, c in enumerate(text):
        if SPEC:
            invariant(codes == {d: ord(d) for d in text[:i]})
        codes[c] = ord(c)
    return codes


def alphabet(text: str) -> int:
    if SPEC:
        ensures(lambda r: r == sum(1 for c in "abc" if c in text))
    count = 0
    for i, c in enumerate("abc"):
        if SPEC:
            invariant(count == sum(1 for d in "abc"[:i] if d in text))
        if c in text:
            count += 1
    return count


def copy_text(s: str) -> str:
    if SPEC:
        ensures(lambda r: r == s)
    out = ""
    for c in s:
        if SPEC:
            invariant(out == done(s))
        out += c
    return out


def vowels_by_letter(s: str) -> int:
    if SPEC:
        ensures(lambda r: r == sum(s.count(v) for v in "aeiou"))
    n = 0
    for v in "aeiou":
        if SPEC:
            invariant(n == sum(s.count(w) for w in done("aeiou")))
        n += s.count(v)
    return n


@lemma
def swap_neighbours(a: tuple[int, ...], j: int) -> None:
    if SPEC:
        requires(0 <= j < len(a) - 1)
        ensures(sorted(a[:j] + (a[j + 1], a[j]) + a[j + 2:]) == sorted(a))
        assert a == a[:j] + (a[j], a[j + 1]) + a[j + 2:]


def sort_neighbours(v: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: all(r[i] <= r[j] for i in range(len(r)) for j in range(i, len(r))))
        ensures(lambda r: sorted(r) == sorted(v))
    r = list(v)
    n = len(r)
    for i in range(n):
        if SPEC:
            invariant(0 <= i <= n and n == len(r) and sorted(r) == sorted(v))
            invariant(all(r[a] <= r[b] for a in range(n - i, n) for b in range(a, n)))
            invariant(all(r[a] <= r[b] for a in range(0, n - i) for b in range(n - i, n)))
        for j in range(n - 1 - i):
            if SPEC:
                invariant(0 <= j <= n - 1 - i and n == len(r) and sorted(r) == sorted(v))
                invariant(all(r[a] <= r[b] for a in range(n - i, n) for b in range(a, n)))
                invariant(all(r[a] <= r[b] for a in range(0, n - i) for b in range(n - i, n)))
                invariant(all(r[a] <= r[j] for a in range(0, j)))
            if r[j] > r[j + 1]:
                if SPEC:
                    before = tuple(r)
                r[j], r[j + 1] = r[j + 1], r[j]
                if SPEC:
                    assert tuple(r) == before[:j] + (before[j + 1], before[j]) + before[j + 2:]
                    swap_neighbours(before, j)
    return r


def rotate_left(xs: Mut[list[int]], places: int) -> None:
    """The last element comes from position 0, because `(n - 1 + k + 1) % n == k`."""
    if SPEC:
        requires(0 <= places < len(xs))
        ensures(lambda _: len(xs) == len(old(xs)))
        ensures(lambda _: all(xs[i] == old(xs)[(i + places) % len(xs)] for i in range(len(xs))))
    for k in range(places):
        if SPEC:
            invariant(len(xs) == len(old(xs)))
            invariant(all(xs[i] == old(xs)[(i + k) % len(old(xs))] for i in range(len(xs))))
        x = xs.pop(0)
        xs.append(x)


def merge(a: tuple[int, ...], b: tuple[int, ...]) -> list[int]:
    """The rests `a[i:]` and `b[j:]` lose their first elements one by one."""
    if SPEC:
        ensures(lambda r: sorted(r) == sorted(a + b))
    out: list[int] = []
    i, j = 0, 0
    while i < len(a) or j < len(b):
        if SPEC:
            invariant(0 <= i <= len(a) and 0 <= j <= len(b))
            invariant(sorted(tuple(out) + a[i:] + b[j:]) == sorted(a + b))
            decreases(len(a) - i + len(b) - j)
        if j == len(b) or (i < len(a) and a[i] <= b[j]):
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
    return out


def common_divisor(a: int, b: int) -> int:
    """The inner loops make `a` and `b` smaller, which is what the outer one needs."""
    if SPEC:
        requires(a >= 1 and b >= 1)
        ensures(lambda r: r >= 1)
    while a != b:
        if SPEC:
            invariant(a >= 1 and b >= 1)
            decreases(a + b)
        while a > b:
            if SPEC:
                invariant(a >= 1)
                decreases(a)
            a -= b
        while b > a:
            if SPEC:
                invariant(b >= 1)
                decreases(b)
            b -= a
    return a


def first_big(xs: list[int], limit: int) -> tuple[int, int]:
    if SPEC:
        ensures(lambda r: r[0] in (0, 7))
    count = 0
    for x in xs:
        if x > limit:
            count = 7
            return count, x
        assert count == 0
    return count, 0


def stops(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r in (1, 2, 3))
    state = 1
    for x in xs:
        if x == 0:
            state = 2
            break
        if x < 0:
            state = 3
            if x < -5:
                return 2
            break
        assert state == 1
    return state


def sum_again(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(xs))
    total = 0
    for x in xs:
        if SPEC:
            invariant(total == sum(done(xs)))
        total += x
    x = total
    return x


def emptied(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == 0)
    ready: list[int] = []
    for i in xs:
        ready.append(i)
    n = 0
    while ready:
        if SPEC:
            invariant(n == 0)
            decreases(len(ready))
        i = ready.pop()
        n += i - i
    return n
