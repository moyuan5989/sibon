# sibon: 2027
"""Records, texts and sorting by a key."""
from dataclasses import dataclass

from sibon import SPEC, ensures, raises


@dataclass(frozen=True, slots=True)
class Player:
    name: str
    score: int


def parse_player(line: str) -> Player:
    """`"Ada, 12"`"""
    if SPEC:
        raises(ValueError)
        ensures(lambda r: r.score >= 0)
    parts = [part.strip() for part in line.split(",")]
    if len(parts) != 2:
        raise ValueError(line)
    score = int(parts[1])                       # raises ValueError itself
    if score < 0:
        raise ValueError(line)
    return Player(parts[0], score)


def best_first(players: list[Player]) -> list[Player]:
    if SPEC:
        ensures(lambda r: len(r) == len(players) and all(p in players for p in r) and all(p in r for p in players))
        ensures(lambda r: all(r[i].score >= r[j].score for i in range(len(r)) for j in range(i, len(r))))
    return sorted(players, key=lambda p: -p.score)


def winner(players: list[Player]) -> Player | None:
    if SPEC:
        ensures(lambda r: len(players) == 0 if r is None else r in players and all(p.score <= r.score for p in players))
    if len(players) == 0:
        return None
    return max(players, key=lambda p: p.score)
