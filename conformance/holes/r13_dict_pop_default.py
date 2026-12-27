# adder: 2027
# id: R13
# title: the default of `dict.pop` stays usable
# source: review of the semantics
# cause: non-name-reference
# stage: borrow
# expect: S501
# fix: the default is moved in
# run: main()
# cpython: 2
# model: 1
from adder import Own


def main() -> int:
    d: dict[str, list[int]] = {}
    xs = [1]
    ys = d.pop("a", xs)
    ys.append(2)
    return len(xs)
