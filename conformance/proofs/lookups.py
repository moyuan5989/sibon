# sibon: 2027
"""What a change at one key of a dictionary or a set does to lists and sorted rows that are made with it. Every function is proved."""
from __future__ import annotations

from bisect import bisect_left, insort

from sibon import SPEC, clone, requires


def oldest_first(weights: dict[int, int], ticks: dict[int, int]) -> list[int]:
    return sorted(list(weights), key=lambda n: ticks.get(n, 0))


def oldest(weights: dict[int, int], ticks: dict[int, int]) -> dict[int, int]:
    """The same weights in another order."""
    return {n: weights[n] for n in oldest_first(weights, ticks)}


def rows(weights: dict[int, int], ticks: dict[int, int]) -> list[tuple[int, int, int]]:
    if SPEC:
        requires(all(n in ticks for n in weights))
    return sorted([(-weight, ticks[n], n) for n, weight in weights.items()])


def one_less(weights: dict[int, int], ticks: dict[int, int], name: int) -> None:
    """The ticks of a name that has no weight do not matter."""
    if SPEC:
        requires(name in weights)
    left, later, before = clone(weights), clone(ticks), oldest_first(weights, ticks)
    del left[name]
    later.pop(name, 0)
    i = before.index(name)
    assert oldest_first(left, later) == before[:i] + before[i + 1:]


def comes_last(weights: dict[int, int], ticks: dict[int, int], name: int) -> None:
    if SPEC:
        requires(name in weights)
    later, before = clone(ticks), oldest_first(weights, ticks)
    later[name] = max(0, max(ticks.values(), default=0)) + 1
    i = before.index(name)
    assert oldest_first(weights, later) == before[:i] + before[i + 1:] + [name]


def put_again(weights: dict[int, int], ticks: dict[int, int], name: int, weight: int) -> None:
    """A dictionary knows who came last, and so does a clock."""
    if SPEC:
        requires(name in weights)
    other, later, known = clone(weights), clone(ticks), oldest(weights, ticks)
    other[name] = weight
    later[name] = max(0, max(ticks.values(), default=0)) + 1
    del known[name]
    known[name] = weight
    assert list(known) == list(oldest(other, later))


def one_row_moves(weights: dict[int, int], some: dict[int, int], name: int, weight: int, now: int) -> None:
    if SPEC:
        requires(name in weights)
    ticks = {n: some.get(n, 0) for n in weights}
    found = rows(weights, ticks)
    found.pop(bisect_left(found, (-weights[name], ticks[name], name)))
    other, later = clone(weights), clone(ticks)
    other[name] = weight
    later[name] = now
    insort(found, (-weight, now, name))
    assert found == rows(other, later)


def one_is_hidden(weights: dict[int, int], hidden: set[int], name: int) -> None:
    if SPEC:
        requires(name in weights and name not in hidden)
    before = [n for n in weights if n not in hidden]
    more = clone(hidden)
    more.add(name)
    i = before.index(name)
    assert [n for n in weights if n not in more] == before[:i] + before[i + 1:]


def hidden_elsewhere(weights: dict[int, int], hidden: set[int], name: int) -> None:
    if SPEC:
        requires(name not in weights)
    more = clone(hidden)
    more.add(name)
    assert [n for n in weights if n not in more] == [n for n in weights if n not in hidden]


def heavier(weights: dict[int, int], limit: int) -> None:
    """Rows are counted by their names."""
    found = rows(weights, weights)
    names = [n for _, _, n in found]
    assert bisect_left(found, (-limit,)) == len([n for n in names if weights[n] > limit])
