# sibon: 2027
def access(rules: list[tuple[str, bool]], path: str) -> bool:
    best = -1
    result = False
    for prefix, allow in rules:
        if path == prefix or path.startswith(prefix + '/'):
            if len(prefix) >= best:
                best = len(prefix)
                result = allow
    return result
