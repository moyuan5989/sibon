# sibon: 2027
"""Callers that need more of a function than its contract says, also from its loops."""
from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, mutating, old, raises


class Clash(Exception):
    pass


@dataclass
class Visit:
    room: str
    slot: int
    names: list[str]


class Plan:
    def __init__(self) -> None:
        self.visits: dict[str, Visit] = {}
        self.count: int = 0

    @mutating
    def add(self, key: str, room: str, slot: int) -> int:
        if SPEC:
            raises(ValueError)
            raises(Clash)
            ensures(self.count == old(self.count) + 1)
        if key in self.visits or slot < 0:
            raise ValueError(key)
        for v in self.visits.values():
            if v.slot == slot and v.room == room:
                raise Clash()
        self.visits[key] = Visit(room, slot, [])
        self.count += 1
        return self.count

    @mutating
    def join(self, key: str, name: str) -> None:
        if SPEC:
            raises(KeyError)
        if key not in self.visits:
            raise KeyError(key)
        for other in self.visits[key].names:
            if other == name:
                raise Clash()
        self.visits[key].names.append(name)

    def busy(self, room: str, slot: int) -> bool:
        for v in self.visits.values():
            if v.room == room and v.slot == slot:
                return True
        return False


def first(xs: list[int], low: int) -> int:
    for i, x in enumerate(xs):
        if x >= low:
            return i
    return -1


def shift(xs: Mut[list[int]], by: int) -> None:
    if SPEC:
        ensures(len(xs) == len(old(xs)))
    xs.append(by)
    xs.pop()
    if by < 0 and xs:
        xs[0] += by


def one_visit(key: str, room: str, slot: int, name: str) -> None:
    if slot >= 0:
        plan = Plan()
        number = plan.add(key, room, slot)
        plan.join(key, name)
        assert number == 1 and plan.visits == {key: Visit(room, slot, [name])}


def same_room_twice(key: str, room: str, slot: int) -> None:
    if slot >= 0 and key != "b":
        plan = Plan()
        plan.add(key, room, slot)
        refused = False
        try:
            plan.add("b", room, slot)
        except Clash:
            refused = True
        assert refused


def added_is_busy(plan: Mut[Plan], key: str, room: str, slot: int) -> None:
    plan.add(key, room, slot)
    busy = plan.busy(room, slot)
    assert busy and slot >= 0


def free_can_be_added(plan: Mut[Plan], key: str, room: str, slot: int) -> None:
    if slot >= 0 and key not in plan.visits and not plan.busy(room, slot):
        before = plan.count
        after = plan.add(key, room, slot)
        assert after == before + 1 and plan.visits[key].slot == slot


def found(xs: list[int], low: int) -> None:
    i = first(xs, low)
    if i >= 0:
        assert xs[i] >= low
    else:
        assert all(x < low for x in xs)


def shifted(xs: Mut[list[int]]) -> None:
    before = xs[:]
    shift(xs, 3)
    assert xs == before
