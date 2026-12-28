# sibon: 2027
# id: V31
# title: an enum has no part that a pattern can take by position
# cause: builtin-table
# stage: types
# expect: S415
# fix: only the builtin classes match themselves
# run: same(Color.RED)
# cpython: raises TypeError
# model: Color.RED
from enum import Enum


class Color(Enum):
    RED = 1
    BLUE = 2


def same(c: Color) -> Color:
    match c:
        case Color(x):
            return x
