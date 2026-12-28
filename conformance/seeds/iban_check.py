# sibon: 2027
def iban_ok(iban: str) -> bool:
    s = iban.replace(' ', '')
    letters = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'
    digits = '0123456789'
    if not 15 <= len(s) <= 34:
        return False
    if any(c not in letters and c not in digits for c in s):
        return False
    if s[0] not in letters or s[1] not in letters or s[2] not in digits or s[3] not in digits:
        return False
    r = s[4:] + s[:4]
    acc = 0
    for c in r:
        v = digits.index(c) if c in digits else letters.index(c) + 10
        acc = (acc * (100 if v >= 10 else 10) + v) % 97
    return acc == 1
