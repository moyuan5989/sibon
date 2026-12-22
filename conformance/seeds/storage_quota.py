# adder: 2027
def apply_ops(quota: int, ops: list[tuple[str, str, int]]) -> tuple[int, list[str]]:
    files: dict[str, int] = {}
    for op, name, size in ops:
        if op == 'put':
            total = sum(files.values()) - files.get(name, 0) + size
            if total <= quota:
                files[name] = size
        elif op == 'delete':
            files.pop(name, None)
    return (sum(files.values()), sorted(files))
