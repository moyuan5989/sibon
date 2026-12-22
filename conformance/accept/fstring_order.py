# adder: 2027
# id: fstring-order
# title: an f-string formats each field before it evaluates the next
# run: main()
# cpython: 'ValueError'
# model: 'ValueError'


def main() -> str:
    big = 10**4300
    z = 0
    try:
        return f"{big}{1 // z}"
    except ValueError:
        return "ValueError"
    except ZeroDivisionError:
        return "ZeroDivisionError"
