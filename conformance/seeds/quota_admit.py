# sibon: 2027
def admit(limit: int, requests: list[tuple[str, int]]) -> list[bool]:
    used: dict[str, int] = {}
    out: list[bool] = []
    for user, cost in requests:
        u = used.get(user, 0)
        if u + cost <= limit:
            used[user] = u + cost
            out.append(True)
        else:
            out.append(False)
    return out
