# adder: 2027
def valid_username(name: str) -> bool:
    if not 3 <= len(name) <= 16:
        return False
    allowed = 'abcdefghijklmnopqrstuvwxyz0123456789_'
    if any(c not in allowed for c in name):
        return False
    if name[0] not in 'abcdefghijklmnopqrstuvwxyz' or name[-1] == '_':
        return False
    return '__' not in name
