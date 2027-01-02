# sibon: 2027
# id: R1
# title: the result of `dict.get` is a second reference to a mutable value
# cause: non-name-reference
# stage: borrow
# expect: S507
# fix: the result of `dict.get` is a view where there is an entry
# run: main()
# cpython: 2
# model: 1


def main() -> int:
    d = {"a": [1]}
    row = d.get("a")
    if row is not None:
        row.append(2)
    return len(d["a"])
