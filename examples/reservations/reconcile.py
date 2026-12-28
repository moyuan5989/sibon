# sibon: 2027
"""Comparing the book with what somebody has counted on the shelves."""
from dataclasses import dataclass

from reservations.book import Book
from sibon import SPEC, Mut, done, ensures, invariant, old


@dataclass(frozen=True, slots=True)
class Difference:
    sku: str
    expected: int
    counted: int
    corrected: bool


def reconcile(book: Mut[Book], counted: dict[str, int]) -> list[Difference]:
    """Take over each count that covers what is set aside, and report every difference."""
    if SPEC:
        ensures(book.held == old(book).held and book.orders == old(book).orders)
        ensures(all(book.shelf.get(sku, 0) == (n if n >= old(book).held.get(sku, 0) else old(book).shelf.get(sku, 0))
                    for sku, n in counted.items()))
        ensures(all(sku in book.shelf for sku in old(book).shelf))
        ensures(all(sku in old(book).shelf or sku in counted for sku in book.shelf))
        ensures(all(sku in counted or n == old(book).shelf.get(sku, 0) for sku, n in book.shelf.items()))
        ensures(lambda r: r == [Difference(sku, old(book).shelf.get(sku, 0), n, n >= old(book).held.get(sku, 0))
                                for sku, n in counted.items() if n != old(book).shelf.get(sku, 0)])
    found: list[Difference] = []
    for sku, n in counted.items():
        if SPEC:
            invariant(book.held == old(book).held and book.orders == old(book).orders)
            invariant(all(book.shelf.get(k, 0) == (m if m >= old(book).held.get(k, 0) else old(book).shelf.get(k, 0))
                          for k, m in done(counted.items())))
            invariant(all(k in book.shelf for k in old(book).shelf))
            invariant(all(k in old(book).shelf or k in counted for k in book.shelf))
            invariant(all(any(k == j for j, _ in done(counted.items())) or book.shelf.get(k, 0) == old(book).shelf.get(k, 0) for k in book.shelf))
            invariant(found == [Difference(k, old(book).shelf.get(k, 0), m, m >= old(book).held.get(k, 0))
                                for k, m in done(counted.items()) if m != old(book).shelf.get(k, 0)])
        expected = book.shelf.get(sku, 0)
        if n != expected:
            fits = n >= book.held.get(sku, 0)
            if fits:
                book.recount(sku, n)
            found.append(Difference(sku, expected, n, fits))
    return found
