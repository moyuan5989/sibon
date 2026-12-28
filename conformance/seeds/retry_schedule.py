# sibon: 2027
def retry_delays(attempts: int, base_ms: int, cap_ms: int) -> list[int]:
    if attempts < 0 or base_ms <= 0 or cap_ms < base_ms:
        raise ValueError('bad')
    out: list[int] = []
    d = base_ms
    for _ in range(attempts):
        out.append(min(d, cap_ms))
        d *= 2
    return out
