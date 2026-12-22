# adder: 2027
def invoice_total(lines: list[tuple[int, int]], discount_pct: int) -> int:
    if not 0 <= discount_pct <= 100:
        raise ValueError('discount')
    subtotal = 0
    for price, qty in lines:
        if price < 0 or qty < 0:
            raise ValueError('line')
        subtotal += price * qty
    return subtotal - subtotal * discount_pct // 100
