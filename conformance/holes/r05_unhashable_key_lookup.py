# adder: 2027
# id: R5
# title: `in` on a dictionary hashes a mutable left operand
# source: docs/research/06_spec_review.md R5
# cause: builtin-table
# stage: types
# expect: S411
# fix: spec 3.3 S411, the left operand of a key lookup is immutable
# run: main()
# cpython: raises TypeError
# model: (True, False)


def has(d: dict[str, int], e: str | list[int]) -> bool:
    return e in d


def main() -> tuple[bool, bool]:
    return (has({"a": 1}, "a"), has({"a": 1}, [1]))
