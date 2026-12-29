"""Row 10, rm family with two m-directions: cells (s, r(core), b1.m, b2.m) mod 5 for every plane <b1, b2> of F_5^5
(20 306 planes).  Reports how many planes have a cell larger than p(n)/125 (cell certificate of the first kind).
Matrix form: M[(s mod 5, r), m mod 5] (exact integers, < 2^53 for n <= 124, so float64 products are exact).
Usage: cell_cert_planes.py n"""
import sys, itertools
from collections import defaultdict
import numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, rvec, pvec
n = int(sys.argv[1]); p = pvec(n); t = p[n] // 125
assert p[n] < 2 ** 53
cores = []
for size, c in cores_upto(5, n):
    if (n - size) % 5 == 0:
        kap = from_abacus(list(c), [()] * 5, 5)
        cores.append(((n - size) // 5, tuple(x % 5 for x in rvec(kap, 5))))
S = max(s for s, _ in cores)
L = [defaultdict(int) for _ in range(S + 1)]; L[0][()] = 1
for i in range(5):
    new = [defaultdict(int) for _ in range(S + 1)]
    for a in range(S + 1):
        for key, x in L[a].items():
            for m in range(S - a + 1):
                new[a + m][key + (m % 5,)] += x * p[m]
    L = new
keys = list(itertools.product(range(5), repeat=5)); kidx = {k: i for i, k in enumerate(keys)}
rows = {}
for s, r in cores:
    rows.setdefault((s % 5, r), np.zeros(3125))
    for key, x in L[s].items():
        rows[(s % 5, r)][kidx[key]] += x
M = np.array(list(rows.values()))
assert M.sum() == p[n]
K = np.array(keys)


def rref(B):
    B = [list(b) for b in B]; r = 0
    for c in range(5):
        pr = next((i for i in range(r, len(B)) if B[i][c] % 5), None)
        if pr is None:
            continue
        B[r], B[pr] = B[pr], B[r]; inv = pow(B[r][c], 3, 5); B[r] = [x * inv % 5 for x in B[r]]
        for i in range(len(B)):
            if i != r and B[i][c]:
                f = B[i][c]; B[i] = [(x - f * y) % 5 for x, y in zip(B[i], B[r])]
        r += 1
    return tuple(map(tuple, B[:r])), r


planes = set()
vecs = list(itertools.product(range(5), repeat=5))
for b1 in vecs:
    for b2 in vecs:
        R, rk = rref((b1, b2))
        if rk == 2:
            planes.add(R)
cnt = 0; worst = 9.0
for b1, b2 in planes:
    g = (K @ np.array(b1) % 5) * 5 + (K @ np.array(b2) % 5)
    G = np.zeros((3125, 25)); G[np.arange(3125), g] = 1
    mx = (M @ G).max() / t
    worst = min(worst, mx); cnt += mx > 1
print(f'n = {n}: {len(planes)} planes, a cell larger than p(n)/125 in {cnt}; smallest largest cell {worst:.4f} t')
