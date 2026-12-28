# sibon: 2027
def split_bill(total: int, people: int) -> list[int]:
    if people < 1 or total < 0:
        raise ValueError('bad')
    base, extra = divmod(total, people)
    return [base + 1 if i < extra else base for i in range(people)]
