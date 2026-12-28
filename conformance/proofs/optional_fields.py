# sibon: 2027
"""Fields whose type a contract narrows, and that the function changes."""
from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, mutating, old, raises, requires


@dataclass(frozen=True, slots=True)
class Idle:
    pass


@dataclass(frozen=True, slots=True)
class Busy:
    job: int


@dataclass(slots=True)
class Slot:
    value: int | None

    @mutating
    def take(self) -> int:
        if SPEC:
            requires(self.value is not None)
            ensures(lambda r: r == old(self.value))
            ensures(self.value is None)
        found = self.value
        self.value = None
        return found


@dataclass(slots=True)
class Worker:
    state: Idle | Busy
    slot: Slot


class Refused(Exception):
    pass


def finish(w: Mut[Worker]) -> int:
    if SPEC:
        requires(isinstance(w.state, Busy))
        ensures(isinstance(w.state, Idle))
        ensures(lambda r: old(w.state) == Busy(r))
    job = w.state.job
    w.state = Idle()
    return job


def keep(w: Mut[Worker], job: int) -> None:
    if SPEC:
        requires(isinstance(w.state, Busy))
        ensures(isinstance(w.state, Busy) and w.state.job == job)
    w.state = Busy(job)


def close(s: Mut[Slot], n: int) -> int:
    if SPEC:
        requires(s.value is not None)
        raises(Refused, n > 0, then=s.value is None)
        ensures(lambda r: r == 1 if s.value is not None else r == 0)
    if n > 0:
        s.value = None
        raise Refused()
    return 1


def empty(w: Mut[Worker]) -> int:
    if SPEC:
        requires(w.slot.value is not None)
        ensures(w.slot.value is None and w.state == old(w.state))
    return w.slot.take()
