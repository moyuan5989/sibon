# adder: 2027
def enabled(flag: str, user_id: int, rules: dict[str, tuple[int, list[int]]]) -> bool:
    if flag not in rules:
        return False
    percent, allow = rules[flag]
    if not 0 <= percent <= 100:
        raise ValueError('percent')
    return user_id in allow or user_id % 100 < percent
