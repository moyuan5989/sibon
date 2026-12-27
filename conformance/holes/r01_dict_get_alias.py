# adder: 2027
# id: R1
# title: the result of `dict.get` is a second reference to a mutable value
# source: review of the semantics
# cause: non-name-reference
# stage: types
# expect: S425
# fix: `dict.get` needs immutable values
# run: main()
# cpython: 2
# model: 1


def main() -> int:
    d = {"a": [1]}
    row = d.get("a")
    if row is not None:
        row.append(2)
    return len(d["a"])
