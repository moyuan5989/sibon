# sibon: 2027
def approved(amount: int, approvals: list[tuple[str, str]]) -> bool:
    rank = {'manager': 1, 'director': 2, 'cfo': 3}
    best: dict[str, int] = {}
    for person, level in approvals:
        if level in rank:
            best[person] = max(best.get(person, 0), rank[level])
    levels = sorted(best.values(), reverse=True)
    if amount <= 1000:
        return len(levels) >= 1
    if amount <= 10000:
        return len(levels) >= 2 and levels[0] >= 2
    return len(levels) >= 2 and levels[0] == 3 and levels[1] >= 2
