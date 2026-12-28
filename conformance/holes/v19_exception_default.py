# sibon: 2027
# id: V19
# title: the default of an exception field means a member of the class
# cause: name-binding
# stage: types
# expect: S403
# fix: defaults of exceptions are checked like those of data classes
# run: f()
# cpython: 2
# model: 1
from dataclasses import dataclass
from sibon import SPEC, ensures
from typing import Literal

N = 1

@dataclass(eq=False)
class Bad(Exception):
    N: int = 2
    code: Literal[1] = N

def f() -> int:
    if SPEC:
        ensures(lambda r: r == 1)
    try:
        raise Bad()
    except Bad as e:
        return e.code
