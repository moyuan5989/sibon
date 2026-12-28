# adder: 2027
# id: V5
# title: `None in text` is not False but an error
# cause: builtin-table
# stage: types
# expect: S411
# fix: `in` on a `str` takes a `str`
# run: f(None, "abc")
# cpython: raises TypeError
# model: False


def f(x: str | None, s: str) -> bool:
    return x in s
