# sibon: 2027
def allocate(seats: int, groups: list[int]) -> list[int]:
    if any(g <= 0 for g in groups):
        raise ValueError('group')
    out: list[int] = []
    for i, g in enumerate(groups):
        if g <= seats:
            seats -= g
            out.append(i)
    return out
