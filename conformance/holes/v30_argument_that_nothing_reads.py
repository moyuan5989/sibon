# sibon: 2027
# id: V30
# title: an argument that `keys` does not have changes the dictionary
# cause: builtin-table
# stage: types
# expect: S415
# fix: check the arguments of every call to a builtin operation, also of the ones that make iterators
# run: walk()
# cpython: raises RuntimeError
# model: raises TypeError
def walk() -> int:
    d = {1: 1, 2: 2}
    n = 0
    for _ in d:
        try:
            for _ in d.keys(bad=d.clear()):
                n += 1
        except TypeError:
            n += 1
    return n
