# adder: 2027
# id: V21
# title: `requires` narrows a field, the function changes it, and `ensures` still uses the narrow type
# source: independent review of version 0.2
# cause: flow-state
# stage: verify
# expect: unproved
# fix: a postcondition forgets the narrowed fields of the parameters that the function can change (done)
# run: after(P(3))
# cpython: None
# model: 3
from dataclasses import dataclass

from adder import SPEC, Mut, ensures, requires


@dataclass(slots=True)
class P:
    x: int | None


def forget(p: Mut[P]) -> None:
    if SPEC:
        requires(p.x is not None)
        ensures(p.x is not None)
    p.x = None


def after(p: Mut[P]) -> int | None:
    if SPEC:
        requires(p.x is not None)
        ensures(lambda r: r is not None)
    forget(p)
    return p.x
