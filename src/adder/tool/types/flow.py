"""Flow states: which names are assigned, and what is known about their types (docs/spec/m1.md, 3.1 and 3.2)."""
from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field

from adder.tool.types.ty import Ty, union

type Path = tuple[str, ...]         # a local name followed by record fields


@dataclass(frozen=True, slots=True)
class State:
    assigned: frozenset[str] = frozenset()
    narrowed: Mapping[Path, Ty] = field(default_factory=dict[Path, Ty])

    def bind(self, names: Iterable[str]) -> State:
        """The names have new values, so earlier narrowing of paths from them is void."""
        new = frozenset(names)
        return State(self.assigned | new, {p: t for p, t in self.narrowed.items() if p[0] not in new})

    def forget(self, names: Iterable[str]) -> State:
        """The names may have been reassigned, or not."""
        gone = frozenset(names)
        return State(self.assigned, {p: t for p, t in self.narrowed.items() if p[0] not in gone})

    def unbind(self, names: Iterable[str]) -> State:
        gone = frozenset(names)
        return State(self.assigned - gone, self.forget(gone).narrowed)

    def through(self, names: Iterable[str], end: State) -> State:
        """The state after a `finally` block that stores to `names` and ends in the state `end`."""
        gone = frozenset(names)
        kept = {p: t for p, t in self.narrowed.items() if p[0] not in gone}
        return State(self.assigned | end.assigned, kept | {p: t for p, t in end.narrowed.items() if p[0] in gone})

    def narrow(self, path: Path, ty: Ty) -> State:
        return State(self.assigned, {**self.narrowed, path: ty})


def join(states: Iterable[State | None]) -> State | None:
    """The state after control paths meet. None stands for a point that cannot be reached."""
    live = [s for s in states if s is not None]
    if not live:
        return None
    first, *rest = live
    assigned = first.assigned.intersection(*(s.assigned for s in rest))
    common = set(first.narrowed).intersection(*(s.narrowed for s in rest))
    return State(assigned, {p: union(s.narrowed[p] for s in live) for p in first.narrowed if p in common})
