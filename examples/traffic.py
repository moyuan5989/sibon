# adder: 2027
"""Enumerations: `match` has to name every member, and the checker says which one is missing."""
from enum import Enum

from adder import SPEC, ensures


class Light(Enum):
    RED = "red"
    GREEN = "green"
    AMBER = "amber"


def after(light: Light) -> Light:
    if SPEC:
        ensures(lambda r: r != light)
    match light:
        case Light.RED:
            return Light.GREEN
        case Light.GREEN:
            return Light.AMBER
        case Light.AMBER:
            return Light.RED


def full_cycle(light: Light) -> Light:
    if SPEC:
        ensures(lambda r: r == light)           # follows from the definition of `after`
    return after(after(after(light)))
