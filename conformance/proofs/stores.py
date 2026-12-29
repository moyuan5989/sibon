# sibon: 2027
"""Classes whose methods rely on facts about all of their objects that nobody wrote down."""
from dataclasses import dataclass

from sibon import mutating


@dataclass
class Talk:
    room: str
    size: int
    names: list[str]
    after: str | None


class Plan:
    def __init__(self) -> None:
        self.rooms: dict[str, int] = {}
        self.talks: dict[str, Talk] = {}
        self.seats: dict[int, tuple[str, str]] = {}
        self.closed: set[str] = set()
        self.last: int = 0

    @mutating
    def room(self, name: str, size: int) -> None:
        if name in self.rooms or size <= 0:
            raise ValueError(name)
        self.rooms[name] = size

    @mutating
    def talk(self, title: str, room: str, after: str | None) -> None:
        if room not in self.rooms or title in self.talks or after is not None and after not in self.talks:
            raise ValueError(title)
        self.talks[title] = Talk(room, self.rooms[room], [], after)

    @mutating
    def close(self, title: str) -> None:
        if title in self.talks:
            self.closed.add(title)

    @mutating
    def book(self, title: str, name: str) -> int:
        if title not in self.talks or title in self.closed:
            raise KeyError(title)
        self.last += 1
        self.talks[title].names.append(name)
        self.seats[self.last] = (title, name)
        return self.last

    @mutating
    def cancel(self, number: int) -> None:
        if number not in self.seats:
            raise KeyError(number)
        del self.seats[number]

    def size(self, number: int) -> int:
        if number not in self.seats:
            raise KeyError(number)
        return self.rooms[self.talks[self.seats[number][0]].room]

    def room_before(self, title: str) -> str | None:
        if title not in self.talks:
            raise KeyError(title)
        after = self.talks[title].after
        return None if after is None else self.talks[after].room

    def share(self, title: str) -> int:
        if title not in self.talks:
            raise KeyError(title)
        return 100 // self.talks[title].size

    def names_of_closed(self) -> list[str]:
        return [name for title in sorted(self.closed) for name in self.talks[title].names]


class Queue:
    def __init__(self, first: int) -> None:
        if first < 0:
            raise ValueError(first)
        self.first: int = first
        self.next: int = first
        self.waiting: dict[int, str] = {}
        self.order: list[int] = []

    @mutating
    def enter(self, name: str) -> int:
        number = self.next
        self.next += 1
        self.waiting[number] = name
        self.order.append(number)
        return number

    @mutating
    def skip(self) -> None:
        self.next += 1

    def fresh(self) -> bool:
        assert self.next not in self.waiting
        return True

    def names(self) -> list[str]:
        return [self.waiting[number] for number in self.order]

    def share(self) -> int:
        return 100 // (self.next + 1)
