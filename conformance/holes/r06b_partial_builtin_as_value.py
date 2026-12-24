# adder: 2027
# id: R6b
# title: a builtin that can fail is passed as a function value
# source: docs/research/07_spec_review.md R6b
# cause: outside-model
# stage: types
# expect: S417
# fix: spec 3.4 S417, a named function value is total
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
