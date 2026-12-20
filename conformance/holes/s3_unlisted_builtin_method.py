# adder: 2027
# id: SC3
# title: a builtin method outside the whitelist raises an unmodelled exception
# source: docs/DESIGN.md 14.2, self-check item 3
# cause: builtin-table
# stage: types
# expect: reject
# fix: DESIGN 4.4, builtin operations enter the subset through a whitelist with complete raise conditions
# run: pad("a", 2**63)
# cpython: raises OverflowError
# model: no exception


def pad(s: str, width: int) -> str:
    return s.center(width)
