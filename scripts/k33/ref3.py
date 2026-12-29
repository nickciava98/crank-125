# Usage: ref3.py L|R N...  (L: read from the left; R: from the right, i.e. on the reversed words)
# Independent reference (numpy, exact integer laws): number of transition tables delta with 3 states for which
# some weights (a, f) make the statistic equidistributed mod 5 on E_N = words of {1,2} of sum N, not ordered.
import itertools, sys
import numpy as np
from collections import Counter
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
A = np.array(list(itertools.product(range(5), repeat=6)))          # (15625, 6), a[2q+l]
F = np.array(list(itertools.product(range(5), repeat=3)))          # (125, 3)
def run(N, rev=False):
    E = [w for w in words(N) if not ordered(w)]
    if rev: E = [w[::-1] for w in E]
    bad = 0
    for d in itertools.product(range(3), repeat=6):
        prof = Counter()
        for w in E:
            q = 0; cnt = [0]*6
            for x in w:
                l = 1 if x == 2 else 0
                cnt[2*q+l] += 1; q = d[2*q+l]
            prof[(tuple(cnt), q)] += 1
        L = np.zeros((len(A), 3, 5), dtype=np.int64)
        for (cnt, q), m in prof.items():
            v = (A @ np.array(cnt)) % 5
            np.add.at(L, (np.arange(len(A)), q, v), m)
        tot = np.zeros((len(A), len(F), 5), dtype=np.int64)
        for q in range(3):
            for r in range(5):
                tot[:, np.arange(len(F)), (r + F[:, q]) % 5] += L[:, q, r][:, None]
        eq = (tot == tot[:, :, :1]).all(axis=2)
        bad += bool(eq.any())
    return bad
REV = sys.argv[1] == 'R'
for N in map(int, sys.argv[2:]): print('R' if REV else 'L', N, run(N, REV), flush=True)
