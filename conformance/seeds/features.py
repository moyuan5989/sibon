# adder: 2027
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Annotated, assert_never

from annotated_types import Ge, MinLen

from adder import (
    SPEC, Mut, Own, clone, decreases, done, ensures, implies, invariant, lemma, old, raises, requires, trace,
)


@dataclass(frozen=True, slots=True)
class Circle:
    radius: int


@dataclass(frozen=True, slots=True)
class Square:
    side: int
    label: str | None = None

    def area(self) -> int:
        return self.side * self.side


type Shape = Circle | Square


class Refused(Exception):
    pass


@dataclass(eq=False)
class Limited(Exception):
    retry_after: int


def push(xs: Mut[list[int]], x: int) -> int:
    xs.append(x)
    return len(xs)


def consume(xs: Own[list[int]]) -> int:
    return len(xs)


def checked(x: int) -> int:
    if SPEC:
        raises(Refused, x < 0)
    if x < 0:
        raise Refused
    return x


def case_0(s: Square) -> int:
    if s.label is None:
        return 0
    return len(s.label)


def case_1(x: int | None, y: str | None) -> bool:
    if x is None or not (y is not None and len(y) > x):
        return False
    return x > len(y)


def case_2(xs: list[int | None]) -> list[int]:
    return [x for x in xs if x is not None]


def case_3(s: Shape) -> int:
    return s.radius if isinstance(s, Circle) else s.area()


def case_5(xs: list[int]) -> int:
    best: int | None = None
    for x in xs:
        if best is None or x > best:
            best = x
    return best if best is not None else 0


def case_6(xs: list[int], ys: list[str]) -> int:
    n = 0
    for x in xs:
        n += x
    for x in ys:
        n += len(x)
    return n


def case_7(xs: list[int]) -> tuple[list[int], list[int]]:
    small: list[int] = []
    large: list[int] = []
    for x in xs:
        if x < 10:
            small.append(x)
        else:
            large.append(x)
    return small, large


def case_8(d: dict[str, list[int]]) -> int:
    n = 0
    for i, (k, v) in enumerate(d.items(), 1):
        n += i * len(k) + sum(v)
    return n


def case_9(d: Mut[dict[str, int]], k: str) -> int | None:
    d[k] = d.get(k, 0) + 1
    return d.pop(k, None)


def total_10(xs: Sequence[int], m: Mapping[str, int]) -> int:
    return sum(xs) + sum(m.values())
def case_10() -> int:
    return total_10([1], {'a': 1}) + total_10((1, 2), {})


def case_11(xs: list[str], order: dict[str, int]) -> list[str]:
    ys = sorted(xs, key=len)
    ys.sort(key=lambda s: (len(s), s), reverse=True)
    return ys


def case_12(xs: Mut[list[int]], i: int, j: int) -> int:
    xs[i], xs[j] = xs[j], xs[i]
    a, b = divmod(i, 2)
    a, b = b, a
    return a + b


def case_13(p: tuple[Shape, bool]) -> int:
    match p:
        case (Circle(r), True):
            return r
        case (Circle(), False):
            return 0
        case (Square(n, None), _):
            return n
        case (Square(n, str(s)), _):
            return n + len(s)


def case_14(n: int) -> int:
    while True:
        if SPEC:
            decreases(n)
        if n <= 0:
            found = n
            break
        n -= 1
    return found


def case_15(d: dict[str, int], k: str) -> int:
    n = 0
    try:
        n = d[k]
        n = checked(n)
    except KeyError:
        n += 1
    except Refused:
        return n
    finally:
        trace(n)
    return n


def case_16(n: int) -> list[tuple[int, str | None]]:
    grid: list[list[int | None]] = [[None] * n for _ in range(n)]
    return [(len(grid), None), (1, 'a')] + [(0, None)]


def case_17(s: Square) -> Square:
    return replace(s, side=s.side + 1)


def case_18(n: Annotated[int, Ge(0)], xs: Annotated[list[int], MinLen(1)]) -> int:
    return n + xs[0]


def case_19(xs: Mut[list[int]], n: int) -> None:
    if SPEC:
        requires(n >= 0)
        raises(ValueError, n > 100, then=xs == old(xs))
        ensures(implies(n > 0, len(xs) == len(old(xs)) + n))
    if n > 100:
        raise ValueError('n')
    for i in range(n):
        if SPEC:
            invariant(len(xs) == len(old(xs)) + len(done(range(n))))
        xs.append(i)


def case_20(x: str | list[int] | None, d: dict[str, int], xs: list[str]) -> int:
    if x is None:
        return len(xs)
    if isinstance(x, list):
        return sum(x)
    return d.get(x, 0) + int(x in d) + int(x in xs)


def case_21(x: list[int] | tuple[int, int] | str, m: Mapping[tuple[int, int], int]) -> int:
    if isinstance(x, tuple):
        match x:
            case (0, b):
                return b
            case (a, _):
                return m.get(x, a) + int(x in m.keys())
    return len(x) if isinstance(x, list) else 0
