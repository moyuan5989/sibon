# adder: 2027
from collections.abc import Callable, Hashable, Sequence
from adder import Mut

def position[T](xs: Sequence[T], wanted: T) -> int | None:
    for i, x in enumerate(xs):
        if x == wanted:
            return i
    return None

def add_new[T: Hashable](xs: Mut[list[T]], more: list[T]) -> int:
    seen = set(xs)
    before = len(xs)
    for x in more:
        if x not in seen:
            seen.add(x)
            xs.append(x)
    return len(xs) - before

def split_by[T](xs: list[T], test: Callable[[T], bool]) -> tuple[list[T], list[T]]:
    yes: list[T] = []
    no: list[T] = []
    for x in xs:
        if test(x):
            yes.append(x)
        else:
            no.append(x)
    return yes, no

def pick[T](flag: bool, a: T, b: T) -> T:
    return a if flag else b

def summary(ns: list[int], names: list[str]) -> str:
    low, high = split_by(ns, lambda n: n < 10)
    all_names = list(names)
    added = add_new(all_names, ["ann", "bob"])
    where = position(all_names, "bob")
    first = pick(len(low) > len(high), "low", "high")
    return first if where is None else f"{first} {where} {added}"
