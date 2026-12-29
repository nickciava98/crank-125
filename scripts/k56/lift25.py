"""k56: sollevamenti mod 25 del Teorema M. L = sum b_i m_i mod 25, b in (Z/25)^5 con b mod 5 in uno dei 16 multinsiemi
buoni. (GKS, L mod 25) e' equidistribuito su Z/5 x Z/25 (crank mod 125) sse L mod 25 e' uniforme sulle partizioni di
n (disaccoppiamento GKS), sse [x^N] C(x) prod_i P(z^{b_i} x) = 0 in Q(z), z radice 25-esima primitiva (le altre per
Galois), N = (n - 4)/5. Zero in Q(z25): coefficienti di y^r, y^{r+5}, ..., y^{r+20} uguali per ogni r.
Uso: lift25.py  (bersagli n = 74, 99, 124)"""
import itertools
NS = [14, 19, 24]
D = max(NS)


def pvec(n):
    p = [1] + [0] * n
    for k in range(1, n + 1):
        for m in range(k, n + 1):
            p[m] += p[m - k]
    return p


p = pvec(D)
e5 = [1] + [0] * D
for k in range(5, D + 1, 5):
    for _ in range(5):
        for m in range(D, k - 1, -1):
            e5[m] -= e5[m - k]
a5 = [sum(e5[i] * p[m - i] for i in range(m + 1)) for m in range(D + 1)]
GOOD = [tuple(int(v) for v in l.split()[0:5]) for l in open(__file__.rsplit("/", 1)[0] + "/teoM_poly_out").read().split("\n")
        if l.startswith("   (")] if False else None
GOOD = [tuple(int(v) for v in l.strip().strip("()").split(",")) for l in open(__file__.rsplit("/", 1)[0] + "/teoM_poly_out")
        if l.startswith("   (")]
assert len(GOOD) == 16


import numpy as np


def series(b):
    S = np.zeros((D + 1, 25), np.int64)
    for m in range(D + 1):
        S[m, (b * m) % 25] = p[m]
    return S


def mul(A, B):
    C = np.zeros((D + 1, 25), np.int64)
    for u in range(25):
        a = A[:, u]
        if not a.any():
            continue
        for v in range(25):
            bb = B[:, v]
            if bb.any():
                C[:, (u + v) % 25] += np.convolve(a, bb)[:D + 1]
    return C


def zero25(v):
    return all(len(set(v[r::5])) == 1 for r in range(5))


cache = {}
def ser(b):
    if b not in cache:
        cache[b] = series(b)
    return cache[b]

tested = 0
hits = {N: 0 for N in NS}
allhit = []
seen = set()
for M in GOOD:
    choices = [[r + 5 * k for k in range(5)] for r in M]
    for lift in itertools.product(*choices):
        key = tuple(sorted(lift))
        if key in seen:
            continue
        seen.add(key)
        G = ser(key[0])
        for b in key[1:]:
            G = mul(G, ser(b))
        tested += 1
        ok_all = True
        for N in NS:
            v = [0] * 25
            for w in range(N + 1):
                c = a5[N - w]
                for u in range(25):
                    v[u] += c * int(G[w][u])
            if zero25(v):
                hits[N] += 1
            else:
                ok_all = False
        if ok_all:
            allhit.append(key)
print("multinsiemi in Z/25 provati:", tested)
print("uniformi mod 25 per bersaglio N (n = 5N+4):", hits)
print("uniformi a tutti e tre i bersagli:", len(allhit), allhit[:10])
