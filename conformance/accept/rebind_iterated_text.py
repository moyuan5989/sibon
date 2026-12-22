# adder: 2027
# id: rebind-iterated-text
# title: an immutable value can be rebound while a loop iterates over it
# run: main()
# cpython: ''
# model: ''


def main() -> str:
    s = "abc"
    for c in s:
        s = s.replace(c, "")
    return s
