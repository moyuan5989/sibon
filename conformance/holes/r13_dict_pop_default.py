# adder: 2027
# id: R13
# title: the default of `dict.pop` stays usable
# source: docs/research/06_spec_review.md R13
# cause: non-name-reference
# stage: borrow
# expect: reject
# fix: spec 7.4, the default is moved in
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
