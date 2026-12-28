# sibon: 2027
"""Ownership: every mutable value has exactly one name. Under that rule CPython's reference
semantics and the checker's value semantics give the same answers."""
from dataclasses import dataclass

from sibon import SPEC, Mut, Own, done, ensures, invariant, mutating, old, requires


def extend(dst: Mut[list[int]], src: list[int]) -> None:
    """`dst` is borrowed exclusively and updated in place. `src` is the default convention:
    a read-only borrow, which the function can neither change nor keep."""
    if SPEC:
        ensures(dst == old(dst) + src)
    for x in src:
        if SPEC:
            invariant(dst == old(dst) + list(done(src)))
        dst.append(x)


def with_header(rows: Own[list[str]], header: str) -> list[str]:
    """`rows` is moved in, so it can be updated in place and handed back without a copy."""
    if SPEC:
        ensures(lambda r: r == [header] + old(rows))
    rows.insert(0, header)
    return rows


@dataclass(slots=True)
class Matrix:
    rows: list[list[int]]
    width: int

    def well_formed(self) -> bool:
        return self.width >= 0 and all(len(row) == self.width for row in self.rows)

    @mutating
    def set(self, i: int, j: int, value: int) -> None:
        if SPEC:
            requires(self.well_formed() and 0 <= i < len(self.rows) and 0 <= j < self.width)
            ensures(self.well_formed() and self.width == old(self.width))
            ensures(len(self.rows) == len(old(self.rows)))
            ensures(all(self.rows[a][b] == (value if a == i and b == j else old(self.rows)[a][b])
                        for a in range(len(self.rows)) for b in range(self.width)))
        self.rows[i][j] = value                 # a path, not an alias: no name for the inner list

    def row_sum(self, i: int) -> int:
        if SPEC:
            requires(0 <= i < len(self.rows))
        row = self.rows[i]                      # a read-only view; it ends when `self` next changes
        return sum(row)


def demo() -> list[str]:
    rows = ["a", "b"]
    table = with_header(rows, "id")             # `rows` was moved; using it again is an error
    copy = table.copy()                         # a second value has to be asked for
    copy.append("c")
    return table
