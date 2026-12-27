# adder: 2027
# id: R7
# title: the exception field `args` is stored as a tuple
# source: review of the semantics
# cause: representation
# stage: types
# expect: S403
# fix: exception fields avoid the attributes of BaseException
# run: main()
# cpython: 'different'
# model: 'equal'
from dataclasses import dataclass


@dataclass(eq=False)
class Bad(Exception):
    args: str


def main() -> str:
    try:
        raise Bad("ab")
    except Bad as e:
        if e.args == "ab":
            return "equal"
        return "different"
