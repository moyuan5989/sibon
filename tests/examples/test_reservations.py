"""What the reservations example promises to its users. Written before the program, from the requirements alone."""
import copy
import random
import shutil
from collections import Counter
from pathlib import Path

import pytest

from reservations.book import Book, Closed, Conflict, UnknownOrder
from reservations.dispatch import Unavailable, ship
from reservations.model import Line, State
from reservations.reconcile import Difference, reconcile
from sibon.tool.source import SourceFile
from sibon.tool.stages import run_contracts

EXAMPLE = Path(__file__).resolve().parents[2] / "examples" / "reservations"


class Warehouse:
    """Is not available for the first `failures` calls."""

    def __init__(self, failures: int = 0) -> None:
        self.failures = failures
        self.calls: list[tuple[str, tuple[tuple[str, int], ...]]] = []

    def dispatch(self, order: str, parts: tuple[tuple[str, int], ...]) -> None:
        self.calls.append((order, parts))
        if self.failures > 0:
            self.failures -= 1
            raise Unavailable()


@pytest.fixture
def book() -> Book:
    made = Book()
    made.receive("tea", 5)
    made.receive("cup", 2)
    return made


def test_stock_arrives(book: Book) -> None:
    book.receive("tea", 3)
    assert (book.available("tea"), book.available("cup"), book.available("pot")) == (8, 2, 0)


def test_an_order_gets_what_is_there(book: Book) -> None:
    order = book.reserve("a", (Line("tea", 4), Line("cup", 3), Line("pot", 1), Line("tea", 4)))
    assert order.granted == (4, 2, 0, 1) and order.state is State.HELD
    assert (book.available("tea"), book.available("cup")) == (0, 0)


def test_a_repeated_order_changes_nothing(book: Book) -> None:
    first = book.reserve("a", (Line("tea", 4),))
    book.receive("tea", 10)
    before = copy.deepcopy(book)
    assert book.reserve("a", (Line("tea", 4),)) == first
    with pytest.raises(Conflict):
        book.reserve("a", (Line("tea", 5),))
    assert book == before


def test_cancelling_gives_back(book: Book) -> None:
    book.reserve("a", (Line("tea", 4), Line("tea", 4)))
    book.reserve("b", (Line("cup", 1),))
    book.cancel("a")
    book.cancel("a")
    assert (book.available("tea"), book.available("cup")) == (5, 1)
    with pytest.raises(Closed):
        ship(book, Warehouse(), "a", 3)


def test_shipping(book: Book) -> None:
    book.reserve("a", (Line("tea", 4), Line("cup", 9)))
    house = Warehouse(failures=2)
    assert ship(book, house, "a", 3)
    assert house.calls == [("a", (("tea", 4), ("cup", 2)))] * 3
    assert (book.available("tea"), book.available("cup")) == (1, 0)
    assert ship(book, house, "a", 3) and len(house.calls) == 3
    with pytest.raises(Closed):
        book.cancel("a")
    assert reconcile(book, {"tea": 1, "cup": 0}) == []


def test_a_warehouse_that_stays_away(book: Book) -> None:
    book.reserve("a", (Line("tea", 4),))
    before = copy.deepcopy(book)
    house = Warehouse(failures=3)
    assert not ship(book, house, "a", 3)
    assert book == before and len(house.calls) == 3
    assert ship(book, house, "a", 1)


def test_every_attempt_is_used(book: Book) -> None:
    book.reserve("a", (Line("tea", 4),))
    house = Warehouse(failures=8)
    assert not ship(book, house, "a", 8) and len(house.calls) == 8


def test_unknown_orders(book: Book) -> None:
    before = copy.deepcopy(book)
    for action in (lambda: book.cancel("x"), lambda: book.order("x"), lambda: ship(book, Warehouse(), "x", 1)):
        with pytest.raises(UnknownOrder):
            action()
    assert book == before


def test_counting_the_shelves(book: Book) -> None:
    book.reserve("a", (Line("tea", 4),))
    found = reconcile(book, {"tea": 3, "cup": 7, "pot": 1})
    assert sorted(found, key=lambda d: d.sku) == [
        Difference("cup", 2, 7, True), Difference("pot", 0, 1, True), Difference("tea", 5, 3, False)]
    assert (book.available("tea"), book.available("cup"), book.available("pot")) == (1, 7, 1)
    assert [d.sku for d in reconcile(book, {"tea": 3, "cup": 7})] == ["tea"]


@pytest.mark.parametrize("seed", range(20))
def test_random_days(seed: int) -> None:
    """Against a model with one counter per question."""
    rng = random.Random(seed)
    book, shelf, orders = Book(), Counter[str](), dict[str, tuple[tuple[Line, ...], tuple[int, ...], str]]()

    def held(sku: str) -> int:
        return sum(n for lines, granted, state in orders.values() if state == "held"
                   for line, n in zip(lines, granted, strict=True) if line.sku == sku)

    for step in range(120):
        sku, n = rng.choice("abc"), rng.randrange(1, 6)
        match rng.randrange(5):
            case 0:
                book.receive(sku, n)
                shelf[sku] += n
            case 1 | 2:
                lines = tuple(Line(rng.choice("abc"), rng.randrange(1, 6)) for _ in range(rng.randrange(4)))
                left = {s: shelf[s] - held(s) for s in "abc"}
                granted: list[int] = []
                for line in lines:
                    granted.append(min(line.count, left[line.sku]))
                    left[line.sku] -= granted[-1]
                assert book.reserve(str(step), lines).granted == tuple(granted)
                orders[str(step)] = lines, tuple(granted), "held"
            case 3 if orders:
                name = rng.choice([*orders])
                lines, given, state = orders[name]
                if state != "cancelled":
                    house = Warehouse(rng.randrange(2))
                    assert ship(book, house, name, 2)
                    sent = Counter({s: 0 for s in "abc"})
                    for s, k in house.calls[-1][1] if house.calls else ():
                        sent[s] += k
                    if state == "held":
                        assert sent == Counter({s: sum(k for li, k in zip(lines, given, strict=True) if li.sku == s) for s in "abc"})
                        shelf.subtract(sent)
                    orders[name] = lines, given, "shipped"
            case _ if orders:
                name = rng.choice([*orders])
                lines, given, state = orders[name]
                if state != "shipped":
                    book.cancel(name)
                    orders[name] = lines, given, "cancelled"
            case _:
                pass
        assert [book.available(s) for s in "abc"] == [shelf[s] - held(s) for s in "abc"]


def test_stock_that_appears_when_an_order_is_shipped(tmp_path: Path) -> None:
    folder = shutil.copytree(EXAMPLE, tmp_path / "reservations")
    file, right = folder / "dispatch.py", "        book.shipped(name)\n"
    file.write_text(file.read_text().replace(right, right + "        book.receive(name, 1)\n"))
    outcome = run_contracts(SourceFile(str(file), file.read_text()), ["ship"])["ship"]
    assert [claim.kind for claim, _ in outcome.failures] == ["postcondition"]
