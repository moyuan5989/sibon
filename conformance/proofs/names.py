# adder: 2027
"""`NewType` and `Literal`."""
from dataclasses import dataclass
from typing import Literal, NewType

from adder import SPEC, Mut, ensures, invariant, raises, requires

UserId = NewType("UserId", int)
Email = NewType("Email", str)
ROOT = UserId(0)

type Mode = Literal["r", "w"]
type Level = Literal[1, 2, -3]
DEFAULT: Mode = "r"


class Missing(Exception):
    pass


@dataclass(frozen=True, slots=True)
class User:
    id: UserId
    email: Email
    boss: UserId | None = None


def next_id(ids: list[UserId]) -> UserId:
    if SPEC:
        ensures(lambda r: r not in ids and r >= 0)
    top = max(ids, default=ROOT)
    return UserId(max(top + 1, 0))


def find(users: dict[UserId, User], who: UserId) -> User:
    if SPEC:
        raises(Missing, who not in users)
        ensures(lambda u: u == users[who])
    if who not in users:
        raise Missing
    return users[who]


def register(users: Mut[dict[UserId, User]], who: UserId, email: Email) -> None:
    if SPEC:
        requires(who not in users)
        ensures(users[who].email == email)
    users[who] = User(who, email)


def domain(email: Email) -> str:
    if SPEC:
        ensures(lambda r: len(r) <= len(email))
    at = email.find("@")
    return email[at + 1:]


def label(user: User) -> str:
    if SPEC:
        requires(abs(user.id) < 10**9)
    text = f"{user.id}: {user.email}"
    return text if user.boss is None else text + "*"


def total(ids: list[UserId]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(ids))
    n = 0
    for i in range(len(ids)):
        if SPEC:
            invariant(n == sum(ids[:i]))
        n += ids[i]
    return n


def first[T](xs: list[T], other: T) -> T:
    if SPEC:
        ensures(lambda r: r == (xs[0] if len(xs) > 0 else other))
    return xs[0] if len(xs) > 0 else other


def lead(ids: list[UserId]) -> UserId:
    if SPEC:
        ensures(lambda r: len(ids) > 0 or r == 0)
    return first(ids, ROOT)


def kind(who: UserId) -> str:
    match who:
        case 0:
            return "root"
        case _:
            return "user"


def boss(user: User) -> UserId:
    if SPEC:
        ensures(lambda r: r == user.id or r == user.boss)
    return user.id if user.boss is None else user.boss


def ordered(ids: list[UserId]) -> list[UserId]:
    if SPEC:
        ensures(lambda r: len(r) == len(ids))
    return sorted(ids, key=lambda i: -i)


@dataclass(frozen=True, slots=True)
class Options:
    mode: Mode
    level: Level | None = None


def flag(mode: Mode) -> int:
    if SPEC:
        ensures(lambda r: r == (4 if mode == "r" else 2))
    if mode == "r":
        return 4
    assert mode == "w"
    return 2


def options(write: bool, level: int) -> Options:
    if SPEC:
        ensures(lambda r: (r.mode == "w") == write and r.level in (None, 1, 2))
    return Options("w" if write else DEFAULT, level if 0 < level < 3 else None)


def level_of(o: Options) -> int:
    if SPEC:
        ensures(lambda r: -3 <= r <= 2 and r != -1)
    return 0 if o.level is None else o.level


def flags(modes: tuple[Mode, ...]) -> int:
    if SPEC:
        ensures(lambda r: 2 * len(modes) <= r <= 4 * len(modes))
    n = 0
    for i, mode in enumerate(modes):
        if SPEC:
            invariant(2 * i <= n <= 4 * i)
        n += flag(mode)
    return n


def matched(mode: Mode) -> int:
    if SPEC:
        ensures(lambda r: r > 0)
    match mode:
        case "r":
            return 1
        case "w":
            return 2
        case _:
            assert False
