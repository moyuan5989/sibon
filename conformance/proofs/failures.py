# sibon: 2027
"""Exception classes with a base: every function is proved."""
from __future__ import annotations

from dataclasses import dataclass

from sibon import SPEC, Mut, ensures, old, raises


class AppError(Exception):
    pass


class NotFound(AppError):
    pass


@dataclass(eq=False)
class Denied(AppError):
    user: str


class Gone(NotFound):
    pass


class ConfigError(ValueError):
    pass


def find(xs: dict[str, int], key: str) -> int:
    if SPEC:
        raises(NotFound, key not in xs)
        ensures(lambda r: r == xs[key])
    if key not in xs:
        raise Gone(key)
    return xs[key]


def allowed(xs: dict[str, int], user: str) -> int:
    if SPEC:
        raises(AppError, user not in xs or xs[user] < 1)
        ensures(lambda r: r >= 1)
    level = find(xs, user)
    if level < 1:
        raise Denied(user)
    return level


def level_of(xs: dict[str, int], user: str) -> int:
    if SPEC:
        ensures(lambda r: r == (xs[user] if user in xs and xs[user] >= 1 else 0))
    try:
        return allowed(xs, user)
    except AppError:
        return 0


def port(text: str) -> int:
    if SPEC:
        raises(ConfigError)
        ensures(lambda r: r > 0)
    try:
        found = int(text)
    except ValueError as error:
        raise ConfigError("not a number") from error
    if found <= 0:
        raise ConfigError("not positive")
    return found


def port_or_default(text: str) -> int:
    if SPEC:
        ensures(lambda r: r > 0)
    try:
        return port(text)
    except ValueError:
        return 80


def which(xs: dict[str, int], user: str) -> str:
    if SPEC:
        ensures(lambda r: r != "other")
    try:
        allowed(xs, user)
        return "ok"
    except NotFound:
        return "not found"
    except Denied as error:
        return "denied " + error.user
    except AppError:
        return "failed"
    except LookupError:
        return "other"


def exchanged(rows: Mut[dict[str, list[list[int]]]], key: str) -> bool:
    """What an exchange of mutable elements raises can be caught."""
    if SPEC:
        ensures(lambda r: r == (key in old(rows) and len(old(rows)[key]) > 1))
        ensures(lambda r: r or rows == old(rows))
    try:
        rows[key][0], rows[key][1] = rows[key][1], rows[key][0]
    except (KeyError, IndexError):
        return False
    return True
