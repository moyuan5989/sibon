# adder: 2027
# id: H1
# title: union members are not disjoint at run time
# source: docs/research/05_design_review.md H1
# cause: representation
# stage: types
# expect: reject
# fix: DESIGN 4.2, union members must be distinguishable run-time classes (no int | bool)
# run: (same(1, True), tag(True))
# cpython: (True, 'int')
# model: (False, 'bool')


def same(a: int | bool, b: int | bool) -> bool:
    return a == b


def tag(x: int | bool) -> str:
    if isinstance(x, int):
        return "int"
    return "bool"
