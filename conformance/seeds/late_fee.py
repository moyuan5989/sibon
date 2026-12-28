# sibon: 2027
def late_fee(days_late: int, amount: int) -> int:
    if days_late <= 3:
        return 0
    fee = (amount // 100) * (days_late - 3)
    return min(fee, amount // 4)
