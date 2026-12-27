# adder: 2027
# id: H1
# title: union members are not disjoint at run time
# source: design review
# cause: representation
# stage: types
# expect: S405
# fix: union members must be distinguishable run-time classes (no int | bool)
# run: (same(1, True), tag(True))
# cpython: (True, 'int')
# model: (False, 'bool')


def same(a: int | bool, b: int | bool) -> bool:
    return a == b


def tag(x: int | bool) -> str:
    if isinstance(x, int):
        return "int"
    return "bool"
