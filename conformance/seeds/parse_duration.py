# sibon: 2027
def parse_duration(text: str) -> int:
    if text == '':
        raise ValueError('empty')
    total = 0
    order = 'hms'
    last = -1
    digits = ''
    for ch in text:
        if ch.isdigit() and ch in '0123456789':
            digits += ch
        elif ch in order:
            k = order.index(ch)
            if digits == '' or k <= last:
                raise ValueError(text)
            total += int(digits) * (3600, 60, 1)[k]
            last = k
            digits = ''
        else:
            raise ValueError(text)
    if digits != '':
        raise ValueError(text)
    return total
