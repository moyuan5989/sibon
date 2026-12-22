# adder: 2027
def allowed(limit: int, window: int, times: list[int]) -> list[bool]:
    kept: list[int] = []
    out: list[bool] = []
    for t in times:
        recent = sum(1 for k in kept if k > t - window)
        if recent < limit:
            kept.append(t)
            out.append(True)
        else:
            out.append(False)
    return out
