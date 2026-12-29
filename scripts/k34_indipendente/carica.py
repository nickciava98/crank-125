def load(path):
    d = {}
    for line in open(path):
        v = list(map(int, line.split()))
        d[tuple(v[:-1])] = v[-1]
    return d
