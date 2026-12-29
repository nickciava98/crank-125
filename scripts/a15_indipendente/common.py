FILL = [(1, 1, 1, 1), (1, 1, 2), (1, 2, 1), (2, 1, 1), (2, 2)]


def p(x):
    return ((x - 2) ** 2) % 5


def words(n):
    out = []

    def rec(rest, acc):
        if rest == 0:
            out.append(tuple(acc))
            return
        acc.append(1)
        rec(rest - 1, acc)
        acc.pop()
        if rest >= 2:
            acc.append(2)
            rec(rest - 2, acc)
            acc.pop()

    rec(n, [])
    return out


def parse(w):
    a = 0
    while a < len(w) and w[a] == 1:
        a += 1
    ts = []
    for x in w[a:]:
        if x == 2:
            ts.append(0)
        else:
            ts[-1] += 1
    return a, ts


def is_ordered(w):
    _, ts = parse(w)
    return all(ts[i] <= ts[i + 1] for i in range(len(ts) - 1))


def crank_from_parts(mu):
    return sum(p(mu[i - 1] - i) - p(i - 1) for i in range(1, len(mu) + 1)) % 5


def K(w):
    a, ts = parse(w)
    mu = [t + 2 for t in reversed(ts)] + [1] * a
    return crank_from_parts(mu)


def in_lambda(w):
    _, ts = parse(w)
    return not any(ts[i] > ts[i + 1] and ts[i + 1] < 4 for i in range(len(ts) - 1))


def cuts(w):
    s, c = 0, {0}
    for x in w:
        s += x
        c.add(s)
    return c


def free_blocks(w, n):
    k = (n - 4) // 5
    c = cuts(w)
    return [j for j in range(k + 1) if 5 * j in c and 5 * j + 4 in c]


def split_at(w, positions):
    """Split w at the given cut positions (cell counts), returns segments."""
    segs, cur, s, pos = [], [], 0, sorted(positions)
    idx = 0
    for x in w:
        while idx < len(pos) and s == pos[idx]:
            segs.append(tuple(cur))
            cur = []
            idx += 1
        cur.append(x)
        s += x
    while idx < len(pos) and s == pos[idx]:
        segs.append(tuple(cur))
        cur = []
        idx += 1
    segs.append(tuple(cur))
    return segs


def cell_template(w, n):
    """Return (template, key, m): template replaces the fillings of G-blocks by None."""
    fb = free_blocks(w, n)
    L, R = min(fb), max(fb)
    G = sorted({L, R})
    positions = []
    for j in G:
        positions += [5 * j, 5 * j + 4]
    segs = split_at(w, positions)
    # segs: [pre, fillG0, mid, fillG1, suf] or [pre, fillG0, suf]
    key = tuple(FILL.index(segs[2 * i + 1]) for i in range(len(G)))
    templ = tuple(seg if i % 2 == 0 else None for i, seg in enumerate(segs))
    return templ, key, (1 if len(G) == 1 else 5)
