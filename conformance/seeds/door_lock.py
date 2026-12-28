# sibon: 2027
def lock_state(code: str, entries: list[str]) -> str:
    state = 'locked'
    fails = 0
    for e in entries:
        if state == 'blocked':
            break
        if e == 'LOCK':
            state = 'locked'
        elif e == code:
            state = 'unlocked'
            fails = 0
        else:
            fails += 1
            if fails == 3:
                state = 'blocked'
    return state
