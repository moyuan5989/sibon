"""The host: ordinary Python that owns the connection to the warehouse. Run it with `python -m reservations.main`."""
import random

from reservations.book import Book
from reservations.dispatch import Unavailable, ship
from reservations.model import Line
from reservations.reconcile import reconcile
from sibon.guard import guarded


class Warehouse:
    """Answers every other time, and does not send a number twice."""

    def __init__(self) -> None:
        self.random = random.Random(1)
        self.sent: dict[str, tuple[tuple[str, int], ...]] = {}

    def dispatch(self, order: str, parts: tuple[tuple[str, int], ...]) -> None:
        if self.random.random() < 0.5:
            raise Unavailable()
        self.sent.setdefault(order, parts)


def main() -> None:
    book, warehouse = Book(), Warehouse()
    book.receive("tea", 5)
    book.receive("cup", 2)
    order = book.reserve("A-1", (Line("tea", 4), Line("cup", 3)))
    print("granted", order.granted)
    print("sent", guarded(ship)(book, warehouse, "A-1", 5), warehouse.sent)
    for difference in guarded(reconcile)(book, {"tea": 1, "cup": 1}):
        print(difference)


if __name__ == "__main__":
    main()
