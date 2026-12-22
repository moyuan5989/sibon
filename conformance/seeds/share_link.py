# adder: 2027
def link_valid(created: int, now: int, ttl: int, max_uses: int, uses: int, revoked: bool) -> str:
    if ttl <= 0 or max_uses <= 0 or uses < 0:
        raise ValueError('bad')
    if revoked:
        return 'revoked'
    if now >= created + ttl:
        return 'expired'
    if uses >= max_uses:
        return 'exhausted'
    return 'ok'
