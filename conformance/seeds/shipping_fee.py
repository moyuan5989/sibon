# sibon: 2027
def shipping_fee(weight_g: int, express: bool, member: bool) -> int:
    if weight_g <= 0:
        raise ValueError('weight')
    fee = 500
    if weight_g > 1000:
        fee += 200 * ((weight_g - 1000 + 499) // 500)
    if express:
        fee *= 2
        return fee // 2 if member else fee
    if member and weight_g <= 5000:
        return 0
    return fee
