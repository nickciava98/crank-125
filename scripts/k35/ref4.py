# Usage: ref4.py N lo hi
# Independent reference for the 4-state Lean checker (CrankFast.zeros4): among the transition codes lo..hi-1 in BFS
# normal form, how many admit SOME weights (a, f) -- all 5^8 * 5^4, no reduction -- making the statistic read from
# the left equidistributed mod 5 on E_N (words of {1,2} of sum N, not ordered). Exact integer laws (numpy).
import itertools, sys
import numpy as np
from collections import Counter
sys.path.insert(0, '../k33')
def words(n):
    if n == 0: return [()]
    if n == 1: return [(1,)]
    return [(1,)+w for w in words(n-1)] + [(2,)+w for w in words(n-2)]
def ordered(w):
    c, runs = 0, []
    for x in reversed(w):
        if x == 2: runs.insert(0, c); c = 0
        else: c += 1
    return all(runs[i] <= runs[i+1] for i in range(len(runs)-1))
def normal(d):
    R = {0}
    for _ in range(3):
        R |= {d[2*q+l] for q in R for l in (0, 1)}
    k = len(R)
    if R != set(range(k)) or any(d[2*j] != j or d[2*j+1] != j for j in range(k, 4)): return False
    fi = [min(i for i in range(8) if d[i] == p) for p in range(1, k)]
    return all(fi[p-1]//2 < p for p in range(1, k)) and all(fi[i] < fi[i+1] for i in range(len(fi)-1))
A = np.array(list(itertools.product(range(5), repeat=8)))
F = np.array(list(itertools.product(range(5), repeat=4)))
N, lo, hi = map(int, sys.argv[1:])
E = [w for w in words(N) if not ordered(w)]
bad = tested = 0
for c in range(lo, hi):
    d = [(c // 4**i) % 4 for i in range(8)]
    if not normal(d): continue
    tested += 1
    prof = Counter()
    for w in E:
        q = 0; cnt = [0]*8
        for x in w:
            l = 1 if x == 2 else 0
            cnt[2*q+l] += 1; q = d[2*q+l]
        prof[(tuple(cnt), q)] += 1
    found = False
    for ch in range(0, len(A), 15625):
        Ac = A[ch:ch+15625]
        L = np.zeros((len(Ac), 4, 5), dtype=np.int64)
        for (cnt, q), m in prof.items():
            v = (Ac @ np.array(cnt)) % 5
            np.add.at(L, (np.arange(len(Ac)), q, v), m)
        tot = np.zeros((len(Ac), len(F), 5), dtype=np.int64)
        for q in range(4):
            for r in range(5):
                tot[:, np.arange(len(F)), (r + F[:, q]) % 5] += L[:, q, r][:, None]
        if (tot == tot[:, :, :1]).all(axis=2).any(): found = True; break
    bad += found
print(f'N = {N}, codes {lo}..{hi-1}: {tested} normal tables, {bad} with an equidistributed (a, f)')
