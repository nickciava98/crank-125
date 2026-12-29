# V7 reference (Python): abacus by brute force and generating-function counts.
import itertools, random
from collections import Counter

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for p in partitions(n - k, k): yield (k,) + p

def abacus(lam):
    l = len(lam); B = 5 * (-(-l // 5)) if l else 5
    beta = [(lam[i - 1] if i <= l else 0) - i + B for i in range(1, B + 1)]
    c = []; m = []
    for r in range(5):
        levs = sorted(b // 5 for b in beta if b % 5 == r)
        c.append(len(levs) - B // 5)
        m.append(sum(lv - k for k, lv in enumerate(levs)))
    return c, m

def csize(c):
    return (5 * sum(x * x for x in c)) // 2 + sum(r * x for r, x in enumerate(c))

PT = [1]
def p(n):
    while len(PT) <= n:
        k = len(PT); s = 0; j = 1
        while True:
            g1 = j * (3 * j - 1) // 2; g2 = j * (3 * j + 1) // 2
            if g1 > k: break
            sg = 1 if j % 2 else -1
            s += sg * PT[k - g1]
            if g2 <= k: s += sg * PT[k - g2]
            j += 1
        PT.append(s)
    return PT[n]

def cores(nmax, R=13):
    out = []
    for c1, c2, c3, c4 in itertools.product(range(-R, R + 1), repeat=4):
        c = (-(c1 + c2 + c3 + c4), c1, c2, c3, c4)
        t = csize(c)
        if t <= nmax: out.append((c, t))
    return out

def gf_pairs(n):
    """Counter of (c, m) -> number of partitions, from the core/quotient model."""
    res = Counter()
    for c, t in cores(n):
        if (n - t) % 5: continue
        M = (n - t) // 5
        for mm in itertools.product(range(M + 1), repeat=5):
            if sum(mm) == M:
                w = 1
                for x in mm: w *= p(x)
                res[(c, mm)] += w
    return res

def brute_pairs(n):
    res = Counter()
    for lam in partitions(n):
        c, m = abacus(lam)
        assert csize(c) + 5 * sum(m) == n, (lam, c, m)
        assert sum(c) == 0
        res[(tuple(c), tuple(m))] += 1
    return res

def counts_from_pairs(pairs, a, b, L):
    v = [0] * L
    for (c, m), w in pairs.items():
        s = sum(a[r] * c[r] for r in range(5)) + sum(b[r] * m[r] for r in range(5))
        v[s % L] += w
    return v
