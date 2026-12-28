# sibon: 2027
"""Sets: every function is proved."""
from dataclasses import dataclass
from enum import Enum

from sibon import SPEC, Mut, done, ensures, implies, invariant, old, raises, requires


class Role(Enum):
    READER = "reader"
    WRITER = "writer"
    OWNER = "owner"


@dataclass(frozen=True, slots=True)
class User:
    name: str
    roles: frozenset[Role]


VOWELS = frozenset({"a", "e", "i", "o", "u"})


def unique(xs: tuple[int, ...]) -> list[int]:
    if SPEC:
        ensures(lambda r: set(r) == set(xs))
        ensures(lambda r: len(r) == len(set(xs)))
    seen: set[int] = set()
    out: list[int] = []
    for x in xs:
        if SPEC:
            invariant(seen == set(done(xs)) and seen == set(out))
            invariant(len(out) == len(seen))
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def has_duplicate(xs: tuple[int, ...]) -> bool:
    if SPEC:
        ensures(lambda r: r == any(xs[i] == xs[j] for j in range(len(xs)) for i in range(j)))
    return len(set(xs)) < len(xs)


def can_write(user: User) -> bool:
    if SPEC:
        ensures(lambda r: implies(Role.OWNER in user.roles, r))
    return not user.roles.isdisjoint({Role.WRITER, Role.OWNER})


def promote(user: User) -> User:
    if SPEC:
        ensures(lambda r: can_write(r) and user.roles <= r.roles and r.name == user.name)
        ensures(lambda r: len(r.roles) <= len(user.roles) + 1)
    return User(user.name, user.roles | frozenset({Role.WRITER}))


def missing(wanted: set[str], present: set[str]) -> list[str]:
    if SPEC:
        ensures(lambda r: all(x in wanted and x not in present for x in r))
        ensures(lambda r: implies(wanted <= present, len(r) == 0))
        ensures(lambda r: all(r[i] < r[i + 1] for i in range(len(r) - 1)))
    return sorted(wanted - present)


def move(source: Mut[set[int]], target: Mut[set[int]], x: int) -> None:
    if SPEC:
        raises(KeyError, x not in source)
        ensures(x in target and x not in source)
        ensures(source | target == old(source) | old(target))
    source.remove(x)
    target.add(x)


def total(xs: set[int]) -> int:
    if SPEC:
        requires(all(x >= 0 for x in xs))
        ensures(lambda r: r == sum(xs) and r >= 0)
    n = 0
    for x in sorted(xs):
        if SPEC:
            invariant(n == sum(done(sorted(xs))) and n >= 0)
        n += x
    return n


def even(xs: set[int]) -> set[int]:
    if SPEC:
        ensures(lambda r: r <= xs and all(x % 2 == 0 for x in r))
        ensures(lambda r: all(x in r for x in xs if x % 2 == 0))
    return {x for x in xs if x % 2 == 0}


def shared(a: set[int], b: set[int]) -> int:
    if SPEC:
        ensures(lambda r: r == len(a) + len(b) - len(a | b))
        ensures(lambda r: r == len(a) - len(a - b))
    return len(a & b)


def starts_with_vowel(word: str) -> bool:
    if SPEC:
        requires(len(word) > 0)
        ensures(lambda r: implies(word[0] == "e", r))
    return word[0] in VOWELS
