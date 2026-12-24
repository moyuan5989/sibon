"""Random programs about control flow: what is known of a few variables where paths meet.

One skeleton, a loop around `try` with handlers and `finally`, is filled with small statements that assign
an optional variable and a list, test them, or leave the loop.
"""
from __future__ import annotations

import random

HEADER = """\
# adder: 2027
from adder import Own


def check(n: int) -> int:
    if n < 0:
        raise ValueError
    return n
"""
TESTS = ("best is None", "best is not None", "isinstance(best, int)", "n is None", "k > 1", "flag")
STORES = ("best = None", "best = None", "best = n", "best = k", "best = 1", "late = k", "late = 2", "row = None", "row = [k]",
          "row = []", "kept = row", "kept = None", "flag = not flag", "k = check(k - 1)", "k += 1", "n = best", "best += 1")
RESULTS = ("best + 1", "late", "n + k", "k", "0 if best is None else best", "len(row)", "0 if row is None else len(row)")


class Skeleton:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng

    def leaf(self, loop: bool, cleanup: bool) -> str:
        roll = self.rng.random()
        if loop and roll < 0.25:
            return self.rng.choice(("break", "break", "continue"))
        if not cleanup and roll < 0.35:
            return self.rng.choice(("raise ValueError", "return 0", "return k"))
        return self.rng.choice(STORES)

    def block(self, depth: int, loop: bool, cleanup: bool = False) -> list[str]:
        lines: list[str] = []
        for _ in range(self.rng.choice((1, 1, 2, 2, 3))):
            lines += self.statement(depth, loop, cleanup)
            if lines[-1].lstrip().startswith(("break", "continue", "return", "raise")):
                break
        return ["    " + line for line in lines]

    def statement(self, depth: int, loop: bool, cleanup: bool) -> list[str]:
        rng, roll = self.rng, self.rng.random()
        if roll < 0.3 and depth < 4:
            other = ["else:", *self.block(depth + 1, loop, cleanup)] if rng.random() < 0.4 else []
            return [f"if {rng.choice(TESTS)}:", *self.block(depth + 1, loop, cleanup), *other]
        if roll < 0.45 and depth < 3:
            return self.protected(depth, loop, cleanup)
        if roll < 0.52 and depth < 3:
            head = rng.choice((f"for i{depth} in range(3):", "while k < 3:", "while True:"))
            return [head, "    k += 1", "    if k > 3:", "        break", *self.block(depth + 1, True, cleanup)]
        return [self.leaf(loop, cleanup)]

    def protected(self, depth: int, loop: bool, cleanup: bool) -> list[str]:
        rng = self.rng
        lines = ["try:", *self.block(depth + 1, loop, cleanup)]
        handled = rng.random() < 0.6
        if handled:
            lines += ["except ValueError:", *self.block(depth + 1, loop, cleanup)]
            if rng.random() < 0.2:
                lines += ["else:", *self.block(depth + 1, loop, cleanup)]
        if not handled or rng.random() < 0.6:
            lines += ["finally:", *self.block(depth + 1, False, True)]
        return lines

    def function(self) -> str:
        rng = self.rng
        start = [f"best: int | None = {rng.choice(('None', 'n', '1'))}", f"row: list[int] | None = {rng.choice(('None', '[1]'))}",
                 f"kept: list[int] | None = {rng.choice(('None', '[2]'))}"]
        loop = [rng.choice(("for i in range(2):", "while True:", "while True:")), *self.block(3, False, True),
                *("    " + line for line in self.protected(1, True, False)),
                *(self.block(1, True) if rng.random() < 0.15 else [])]
        result = rng.choice(RESULTS)
        shape = rng.random()
        end = f"return {result}" if shape < 0.7 else "return len([row, kept])"
        return "\n".join(["def f(n: int | None, k: int, flag: bool) -> int:",
                          *("    " + line for line in [*start, *loop, end])])


def program(rng: random.Random) -> str:
    return HEADER + "\n\n" + Skeleton(rng).function() + "\n"
