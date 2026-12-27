# adder: 2027
# id: R6b
# title: a builtin that can fail is passed as a function value
# source: review of the semantics
# cause: outside-model
# stage: types
# expect: S417
# fix: a named function value is total
# run: main()
# cpython: 'app raised ValueError'
# model: an undeclared exception
from collections.abc import Callable


def app(g: Callable[[int], str]) -> str:
    return g(-1)


def main() -> str:
    try:
        return app(chr)
    except ValueError:
        return "app raised ValueError"
