# sibon: 2027
def light_after(seconds: int) -> str:
    if seconds < 0:
        raise ValueError('neg')
    t = seconds % 60
    if t < 30:
        return 'green'
    if t < 35:
        return 'yellow'
    return 'red'
