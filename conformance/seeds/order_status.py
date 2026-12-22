# adder: 2027
def apply_events(events: list[str]) -> str:
    moves = {('new', 'pay'): 'paid', ('new', 'cancel'): 'cancelled', ('paid', 'ship'): 'shipped',
             ('paid', 'refund'): 'refunded', ('shipped', 'deliver'): 'delivered'}
    state = 'new'
    for e in events:
        if (state, e) not in moves:
            raise ValueError(e)
        state = moves[(state, e)]
    return state
