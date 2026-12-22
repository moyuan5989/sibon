# adder: 2027
def loyalty_tier(purchases: list[int]) -> str:
    total = sum(purchases)
    count = sum(1 for p in purchases if p > 0)
    if total >= 100000 and count >= 10:
        return 'gold'
    if total >= 50000:
        return 'silver'
    if count >= 1:
        return 'bronze'
    return 'none'
