# sibon: 2027
"""Reachability in a directed graph."""
from sibon import SPEC, decreases, done, ensures, invariant, requires


def reachable(edges: dict[int, tuple[int, ...]], start: int) -> set[int]:
    if SPEC:
        requires(all(t in edges for ts in edges.values() for t in ts) and start in edges)
        ensures(lambda r: start in r and all(t in r for n in r for t in edges[n]))
    seen: set[int] = {start}
    todo: list[int] = [start]
    while len(todo) > 0:
        if SPEC:
            invariant(start in seen and seen <= set(edges))
            invariant(all(n in seen for n in todo))
            invariant(all(n in todo or all(t in seen for t in edges[n]) for n in seen))
            decreases(len(edges) - len(seen), len(todo))
            seen_before, todo_before = len(seen), len(todo)
        node = todo.pop()
        for n in edges[node]:
            if SPEC:
                invariant(start in seen and seen <= set(edges))
                invariant(all(m in seen for m in todo) and all(t in seen for t in done(edges[node])))
                invariant(all(m == node or m in todo or all(t in seen for t in edges[m]) for m in seen))
                invariant(len(seen) >= seen_before)
                invariant(len(seen) - seen_before == len(todo) - todo_before + 1)
            if n not in seen:
                seen.add(n)
                todo.append(n)
    return seen
