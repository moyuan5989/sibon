# sibon: 2027
# id: SC3
# title: a padding width outside the machine range raises OverflowError
# cause: builtin-table
# stage: verify
# expect: unproved
# fix: the width must fit a machine word
# run: pad("a", 2**63)
# cpython: raises OverflowError
# model: no exception


def pad(s: str, width: int) -> str:
    return s.center(width)
