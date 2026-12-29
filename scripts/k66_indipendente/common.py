import itertools

P5 = 5


def core_size(c):
    return (5 * sum(x * x for x in c)) // 2 + sum(i * x for i, x in enumerate(c))


def Q(x):
    return sum(i * i * v for i, v in enumerate(x)) % 5


def cores_by_size(nmax):
    out = {}
    B = 1
    while 5 * B * B / 2 - 4 * B <= nmax + 50:
        B += 1
    B += 2
    for t in itertools.product(range(-B, B + 1), repeat=4):
        c = t + (-sum(t),)
        s = core_size(c)
        if s <= nmax:
            out.setdefault(s, []).append(c)
    return out


def partitions_count(nmax):
    p = [0] * (nmax + 1)
    p[0] = 1
    for k in range(1, nmax + 1):
        for n in range(k, nmax + 1):
            p[n] += p[n - k]
    return p


def series_mul(a, b, nmax):
    r = [0] * (nmax + 1)
    for i, x in enumerate(a[: nmax + 1]):
        if x:
            for j, y in enumerate(b[: nmax + 1 - i]):
                r[i + j] += x * y
    return r


def core_gf(nmax):
    # prod (1-q^{5k})^5 / (1-q^k)
    g = [0] * (nmax + 1)
    g[0] = 1
    for k in range(1, nmax + 1):
        for n in range(k, nmax + 1):
            g[n] += g[n - k]
    for k in range(1, nmax // 5 + 1):
        for _ in range(5):
            for n in range(nmax, 5 * k - 1, -1):
                g[n] -= g[n - 5 * k]
    return g


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for f in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - f, f):
            yield (f,) + rest


def charges_of_partition(lam):
    # beads at lam_j - j + L, j=1..L, L multiple of 5; charge = beads on runner i - L/5
    L = 5 * ((len(lam) + 5) // 5)
    lamx = list(lam) + [0] * (L - len(lam))
    beads = [lamx[j - 1] - j + L for j in range(1, L + 1)]
    cnt = [0] * 5
    for b in beads:
        cnt[b % 5] += 1
    return tuple(x - L // 5 for x in cnt), beads, L


def core_from_beads(beads, L):
    runners = [[] for _ in range(5)]
    for b in beads:
        runners[b % 5].append(b)
    newbeads = []
    for i in range(5):
        k = len(runners[i])
        newbeads += [i + 5 * t for t in range(k)]
    newbeads.sort(reverse=True)
    lam = [b - (L - j) for j, b in enumerate(newbeads)]
    # b = lam_j - j + L with j starting at 1 -> lam_j = b + j - L
    lam = [b + (j + 1) - L for j, b in enumerate(newbeads)]
    return tuple(x for x in lam if x > 0)


def has_5hook(lam):
    # hook lengths
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    for i, li in enumerate(lam):
        for j in range(li):
            if li - j - 1 + conj[j] - i - 1 + 1 == 5:
                return True
    return False


def necklace_dist(kmax):
    """N[k][a][b] = #{m in N^5: sum=k, sum i m_i = a mod5, Q(m)=b}, then min=0 via subtraction."""
    # all vectors
    A = [[[0] * 5 for _ in range(5)] for _ in range(kmax + 1)]
    # DP over runners
    cur = [{(0, 0): 1}] + [dict() for _ in range(kmax)]
    cur = [[[0] * 5 for _ in range(5)] for _ in range(kmax + 1)]
    cur[0][0][0] = 1
    for i in range(5):
        new = [[[0] * 5 for _ in range(5)] for _ in range(kmax + 1)]
        for k in range(kmax + 1):
            for a in range(5):
                for b in range(5):
                    v = cur[k][a][b]
                    if not v:
                        continue
                    for m in range(0, kmax - k + 1):
                        new[k + m][(a + i * m) % 5][(b + i * i * m) % 5] += v
        cur = new
    res = []
    for k in range(kmax + 1):
        row = [cur[k][0][b] - (cur[k - 5][0][b] if k >= 5 else 0) for b in range(5)]
        res.append(row)
    return res
