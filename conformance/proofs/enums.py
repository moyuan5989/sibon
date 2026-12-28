# sibon: 2027
"""Enumerations: every function is proved."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, auto

from sibon import SPEC, ensures, implies, invariant, requires


class Light(Enum):
    RED = "red"
    GREEN = "green"
    AMBER = "amber"

    def stops(self) -> bool:
        if SPEC:
            ensures(lambda r: r == (self != Light.GREEN))
        return self is Light.RED or self is Light.AMBER

    def next(self, times: int = 1) -> Light:
        if SPEC:
            ensures(lambda r: r == self if times <= 0 else True)
        return self if times <= 0 else Light.start() if self is Light.AMBER else after(self)

    @staticmethod
    def start() -> Light:
        if SPEC:
            ensures(lambda r: r == Light.RED)
        return Light.RED


class Level(Enum):
    LOW = auto()
    HIGH = 10
    TOP = auto()


@dataclass(frozen=True, slots=True)
class Lamp:
    light: Light
    level: Level | None = Level.LOW


START = Light.RED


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


def three_steps(light: Light) -> Light:
    if SPEC:
        ensures(lambda r: r == light)
    return after(after(after(light)))


def rank(lamp: Lamp) -> int:
    if SPEC:
        ensures(lambda r: r in (0, 1, 10, 11))
        ensures(lambda r: (r == 0) == (lamp.level is None))
    return 0 if lamp.level is None else lamp.level.value


def label(light: Light) -> str:
    if SPEC:
        ensures(lambda r: len(r) >= 3)
    names = {Light.RED: "stop", Light.GREEN: "go!"}
    return names[light] if light in names else light.name


def start(level: Level) -> Lamp:
    if SPEC:
        requires(level != Level.LOW)
        ensures(lambda r: r.light == START and r != Lamp(START))
    return Lamp(START, level)


def lit(lamps: tuple[Lamp, ...], light: Light) -> int:
    if SPEC:
        ensures(lambda r: 0 <= r <= len(lamps))
        ensures(lambda r: implies(all(lamp.light != light for lamp in lamps), r == 0))
    n = 0
    for i, lamp in enumerate(lamps):
        if SPEC:
            invariant(0 <= n <= i)
            invariant(implies(all(lamps[j].light != light for j in range(i)), n == 0))
        if lamp.light == light:
            n += 1
    return n


def waits(lights: tuple[Light, ...]) -> int:
    if SPEC:
        ensures(lambda r: (r == 0) == all(x == Light.GREEN for x in lights))
    return sum(1 for x in lights if x.stops())
