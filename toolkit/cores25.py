"""5-cores of a fixed size N (125k+124): statistics (L mod 25, M mod 5) with L linear in r mod 25 and M linear
in r mod 5, equidistributed on Z/25 x Z/5 (13/12/2026). Exhaustive over L in (Z/25)^5 (chunks), then over M in F_5^5.
Usage: python3 cores25.py N [N ...]   (prints the pairs valid for every N given)"""
import itertools
import sys
import numpy as np
from ctk import cores_upto, from_abacus, rvec

t = 5
Ns = [int(x) for x in sys.argv[1:]]
cs = cores_upto(t, max(Ns))
R = {N: np.array([rvec(from_abacus(list(c), [()] * t, t), t) for size, c in cs if size == N], dtype=np.int64) for N in Ns}
for N in Ns:
    print('N=%d: %d cores, distinct r mod 5 / 25 / 125: %d / %d / %d' % (N, len(R[N]), len({tuple(x) for x in R[N] % 5}),
          len({tuple(x) for x in R[N] % 25}), len({tuple(x) for x in R[N] % 125})), flush=True)
allL = np.array(list(itertools.product(range(25), repeat=t)), dtype=np.int64)
allL = allL[(allL % 5).any(axis=1)]  # L of order 25
good = np.ones(len(allL), dtype=bool)
for N in Ns:
    m = len(R[N]) // 25
    for a in range(0, len(allL), 200000):
        V = (R[N] @ allL[a:a + 200000].T) % 25  # cores x L
        cnt = np.stack([(V == v).sum(axis=0) for v in range(25)])
        good[a:a + 200000] &= (cnt == m).all(axis=0)
    print('  L equidistributed mod 25 on all N up to %d: %d' % (N, good.sum()), flush=True)
Ls = allL[good]
# one L per cyclic subgroup: canonical = smallest index among unit multiples
units = [u for u in range(25) if u % 5]
keyset = set()
reps = []
for L in Ls:
    key = min(tuple((u * L) % 25) for u in units)
    if key not in keyset:
        keyset.add(key)
        reps.append(np.array(key))
print('L up to units of Z/25:', len(reps), flush=True)
allM = np.array(list(itertools.product(range(5), repeat=t)), dtype=np.int64)[1:]
pairs = []
for L in reps:
    okM = np.ones(len(allM), dtype=bool)
    for N in Ns:
        m = len(R[N]) // 125
        code = ((R[N] @ L) % 25)[:, None] * 5 + ((R[N] % 5) @ allM.T) % 5
        srt = np.sort(code, axis=0)
        okM &= (srt == np.repeat(np.arange(125), m)[:, None]).all(axis=0)
    for M in allM[okM]:
        pairs.append((tuple(int(x) for x in L), tuple(int(x) for x in M)))
print('pairs (L, M) equidistributed in Z25 x Z5 on every N:', len(pairs))
for p in pairs[:20]:
    print('   ', p)
