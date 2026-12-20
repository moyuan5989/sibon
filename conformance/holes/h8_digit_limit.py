# adder: 2027
# id: H8
# title: the 4300-digit limit also applies to int(s)
# source: docs/research/05_design_review.md H8
# cause: builtin-table
# stage: verify
# expect: reject
# fix: DESIGN 4.4, int(s) carries len(s) <= 4300; 4.7, trace never raises
# run: parse("0" * 4301)
# cpython: raises ValueError
# model: 0
from adder import SPEC, requires


def parse(digits: str) -> int:
    if SPEC:
        requires(len(digits) >= 1 and all("0" <= c <= "9" for c in digits))
    return int(digits)
