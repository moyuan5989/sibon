# adder: 2027
def can(roles: list[str], action: str) -> bool:
    if 'banned' in roles:
        return False
    if 'admin' in roles:
        return True
    if action == 'read':
        return 'viewer' in roles or 'editor' in roles
    if action == 'write':
        return 'editor' in roles
    return False
