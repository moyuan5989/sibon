# sibon: 2027
from sibon import Mut


class Room:
    def __init__(self, size: int) -> None:
        self.size = size
        self.visits: list[int] = []
        self.notes: dict[str, list[str]] = {}


def book(rooms: Mut[dict[int, Room]], number: int, day: int) -> int:
    room = rooms[number]
    visits = room.visits
    visits.append(day)
    room.size += 1
    return len(visits) + room.size


def note(rooms: Mut[dict[int, Room]], number: int, key: str, text: str) -> int:
    notes = rooms[number].notes.setdefault(key, [])
    notes.append(text)
    notes.append(key)
    return len(rooms[number].notes[key])


def grow(rooms: Mut[dict[int, Room]], grid: Mut[list[list[int]]]) -> int:
    for number, room in rooms.items():
        room.size += number
        for row in grid:
            row.append(room.size)
    for i, row in enumerate(grid):
        first = row
        first.insert(0, i)
        if len(row) > 4:
            break
    return sum(len(row) for row in grid)


def swapped(grid: Mut[list[list[int]]], i: int, n: int) -> int:
    row = grid[i]
    for k in range(n):
        row.append(k)
        i += 1
    row = grid[0]
    row.reverse()
    grid[0], grid[-1] = grid[-1], grid[0]
    return len(grid[0])


def tried(rows: Mut[dict[str, list[int]]], key: str) -> int:
    try:
        row = rows[key]
        row.append(row.pop() + 1)
    except (KeyError, IndexError):
        row = rows.setdefault("new", [])
        row.append(0)
    return len(rows)
