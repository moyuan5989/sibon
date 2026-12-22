# adder: 2027
def vend(price: int, coins: list[int]) -> tuple[bool, int]:
    paid = 0
    for c in coins:
        if c not in (5, 10, 25, 100):
            continue
        paid += c
        if paid >= price:
            return (True, paid - price)
    return (False, paid)
