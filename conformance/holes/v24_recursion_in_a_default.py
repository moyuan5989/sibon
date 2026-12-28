# sibon: 2027
# id: V24
# title: a recursion through the default of a field is not seen
# cause: termination
# stage: verify
# expect: unproved
# fix: a function that creates an object calls the functions in the defaults that it uses
# run: make()
# cpython: raises RecursionError
# model: 0
from dataclasses import dataclass, field

from sibon import SPEC, ensures


def make() -> int:
    if SPEC:
        ensures(lambda r: r == r + 1)
    return Ticket().number


@dataclass(frozen=True, slots=True)
class Ticket:
    number: int = field(default_factory=make)
