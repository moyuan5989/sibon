# adder: 2027
# id: R2
# title: a swap evaluates the second target index after the first store
# source: review of the semantics
# cause: effect-order
# stage: borrow
# expect: S506
# fix: swap indices do not read the list
# run: main()
# cpython: 331
# model: 321


def main() -> int:
    g = [[0], [0, 0], [0, 0, 0]]
    g[0], g[len(g[0])] = g[len(g[0])], g[0]
    g[0].append(7)
    return len(g[0]) * 100 + len(g[1]) * 10 + len(g[2])
