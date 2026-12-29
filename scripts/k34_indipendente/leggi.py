"""Leggi esatte di K_F e K_rw: forza bruta (n piccoli), DP per K_F, GKS per K_rw."""
from collections import Counter
from itertools import product


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def kf_cell(lam):
    l1 = lam[0] if lam else 0
    ell = len(lam)
    om = sum(1 for x in lam if x == 1)
    g = sum(1 for x in lam if x > om)
    flag = 1 if om == 0 else 0
    return (flag, l1 % 5, ell % 5, om % 5, g % 5)


def abacus(lam):
    ell = len(lam)
    B = 5 * ((ell + 4) // 5) if ell else 5
    lamx = list(lam) + [0] * (B - ell)
    beta = [lamx[i - 1] - i + B for i in range(1, B + 1)]
    runners = [sorted(b // 5 for b in beta if b % 5 == j) for j in range(5)]
    m = [sum(lv) - len(lv) * (len(lv) - 1) // 2 for lv in runners]
    # nucleo: perle spinte in basso su ogni filo
    cb = sorted((j + 5 * t for j in range(5) for t in range(len(runners[j]))), reverse=True)
    core = [cb[i - 1] + i - B for i in range(1, B + 1)]
    core = tuple(x for x in core if x > 0)
    return core, m


def rvec(core):
    r = [0] * 5
    for i, row in enumerate(core, 1):
        for j in range(1, row + 1):
            r[(j - i) % 5] += 1
    return tuple(r)


def krw_cell(lam):
    core, m = abacus(lam)
    s = sum(m)
    w = sum(i * mi for i, mi in enumerate(m))
    return (s % 5,) + tuple(x % 5 for x in rvec(core)) + (w % 5,)


def brute(n, which="F"):
    f = kf_cell if which == "F" else krw_cell
    return Counter(f(lam) for lam in partitions(n))


# ---------------- DP per K_F ----------------
def _sweep(lo, hi, smax):
    """Partizioni in parti di [lo,hi], taglia <= smax.
    Ritorna (tot[s][c], lead[s][a][c]) con c = #parti mod 5, a = parte massima mod 5
    (lead solo per partizioni non vuote; tot include la vuota)."""
    T = [[0] * 5 for _ in range(smax + 1)]
    T[0][0] = 1
    lead = [[[0] * 5 for _ in range(5)] for _ in range(smax + 1)]
    for k in range(lo, min(hi, smax) + 1):
        for s in range(k, smax + 1):
            src = T[s - k]
            dst = T[s]
            for c in range(5):
                dst[(c + 1) % 5] += src[c]
        a = k % 5
        for s in range(k, smax + 1):
            src = T[s - k]
            L = lead[s][a]
            for c in range(5):
                L[(c + 1) % 5] += src[c]
    return T, lead


def kf_dp(n):
    law = Counter()
    if n == 0:
        law[(1, 0, 0, 0, 0)] = 1
        return law
    for om in range(0, n + 1):
        m = n - om
        flag = 1 if om == 0 else 0
        if m == 0:
            law[(flag, 1 % 5, om % 5, om % 5, 0)] += 1
            continue
        lo = max(om + 1, 2)
        _, Bl = _sweep(lo, n, m)
        TA, Al = _sweep(2, om, m) if om >= 2 else ([[1, 0, 0, 0, 0]] + [[0] * 5 for _ in range(m)], None)
        for sb in range(0, m + 1):
            sa = m - sb
            if sb > 0:
                for a in range(5):
                    for cb in range(5):
                        x = Bl[sb][a][cb]
                        if not x:
                            continue
                        for ca in range(5):
                            y = TA[sa][ca]
                            if y:
                                law[(flag, a, (om + ca + cb) % 5, om % 5, cb % 5)] += x * y
            else:
                # beta vuota: la parte massima viene da alpha (sa = m > 0)
                for a in range(5):
                    for ca in range(5):
                        y = Al[sa][a][ca] if Al else 0
                        if y:
                            law[(flag, a, (om + ca) % 5, om % 5, 0)] += y
    return law


# ---------------- GKS per K_rw ----------------
def core_from_charge(c, N=15):
    B = 5 * N
    beads = sorted((j + 5 * t for j in range(5) for t in range(N + c[j])), reverse=True)
    lam = [beads[i - 1] + i - B for i in range(1, B + 1)]
    return tuple(x for x in lam if x > 0)


def cores_upto(n, R=9):
    out = []
    for c4 in product(range(-R, R + 1), repeat=4):
        c = list(c4) + [-sum(c4)]
        if abs(c[4]) > R:
            continue
        k = core_from_charge(c)
        if sum(k) <= n:
            out.append(k)
    return out


def pnum(N):
    p = [1] + [0] * N
    for k in range(1, N + 1):
        for s in range(k, N + 1):
            p[s] += p[s - k]
    return p


def krw_gks(n, cores=None):
    if cores is None:
        cores = cores_upto(n)
    S = n // 5
    p = pnum(S)
    # F[s][w]: 5-uple con somma s e sum i*m_i = w mod 5
    F = [[0] * 5 for _ in range(S + 1)]
    F[0][0] = 1
    for i in range(5):
        G = [[0] * 5 for _ in range(S + 1)]
        for s in range(S + 1):
            for w in range(5):
                if F[s][w]:
                    for mi in range(0, S - s + 1):
                        G[s + mi][(w + i * mi) % 5] += F[s][w] * p[mi]
        F = G
    law = Counter()
    for k in cores:
        sz = sum(k)
        if sz > n or (n - sz) % 5:
            continue
        s = (n - sz) // 5
        rv = tuple(x % 5 for x in rvec(k))
        for w in range(5):
            if F[s][w]:
                law[(s % 5,) + rv + (w,)] += F[s][w]
    return law
