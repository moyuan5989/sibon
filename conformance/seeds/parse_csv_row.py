# sibon: 2027
def parse_row(line: str) -> list[str]:
    fields: list[str] = []
    i = 0
    n = len(line)
    while True:
        if i < n and line[i] == '"':
            i += 1
            buf = ''
            while True:
                if i >= n:
                    raise ValueError('unterminated')
                if line[i] == '"':
                    if i + 1 < n and line[i + 1] == '"':
                        buf += '"'
                        i += 2
                        continue
                    i += 1
                    break
                buf += line[i]
                i += 1
            fields.append(buf)
            if i < n and line[i] != ',':
                raise ValueError('after quote')
        else:
            j = line.find(',', i)
            if j == -1:
                j = n
            fields.append(line[i:j])
            i = j
        if i >= n:
            return fields
        i += 1
