# adder: 2027
# id: H6
# title: frozendict as a set element or dict key is unordered in hashing
# source: docs/research/05_design_review.md H6
# cause: representation
# stage: types
# expect: reject
# fix: DESIGN 4.2, keys and set elements contain no frozendict
# run: count()
# cpython: (1, 1, 'x')
# model: (2, 2, 'x')


def count() -> tuple[int, int, str]:
    a = frozendict({"x": 1, "y": 2})
    b = frozendict({"y": 2, "x": 1})
    s = frozenset((a, b))
    d: dict[frozendict[str, int], int] = {}
    d[a] = 1
    d[b] = 2
    first = ""
    for k in d:
        for name in k:
            first = name
            break
    return (len(s), len(d), first)
