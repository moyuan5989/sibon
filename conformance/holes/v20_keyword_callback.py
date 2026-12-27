# adder: 2027
# id: V20
# title: a function value is called by position, but its parameter is keyword-only
# source: external review of version 0.2
# cause: name-binding
# stage: types
# expect: S417
# fix: functions with keyword-only parameters are not function values (done)
# run: f()
# cpython: raises TypeError
# model: [1, 2]
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class A:
    def get(self, *, n: int) -> int:
        return n

def f() -> list[int]:
    return sorted([2, 1], key=A().get)
