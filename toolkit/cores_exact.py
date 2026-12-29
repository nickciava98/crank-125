"""5-cores of a fixed size N (N = 125k+124): F_5-linear k-tuples in r(core) equidistributed in (Z/5)^k (13/12/2026).
Usage: python3 cores_exact.py t k N [N ...]"""
import sys
import numpy as np
from ctk import cores_upto, from_abacus, rvec
from subsp import zero_subspaces

t, k = int(sys.argv[1]), int(sys.argv[2])
allc = {}
Ns = [int(x) for x in sys.argv[3:]]
cs = cores_upto(t, max(Ns))
for N in Ns:
    T = np.zeros((t,) * t, dtype=np.int64)
    cnt = 0
    for size, c in cs:
        if size == N:
            T[tuple(x % t for x in rvec(from_abacus(list(c), [()] * t, t), t))] += 1
            cnt += 1
    R, free, dmax, bases = zero_subspaces(T, t, k)
    print('t=%d N=%d: a_t(N)=%d, distinct r mod t=%d, dimR=%d, max dim %d, %d subspaces of dim %d'
          % (t, N, cnt, int((T > 0).sum()), len(R), dmax, len(bases), k), flush=True)
    for B, ok in bases[:5]:
        print('    ', B, ok)
