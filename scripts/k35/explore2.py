import sys, itertools
from collections import defaultdict, Counter
import numpy as np
sys.path.insert(0, '../../toolkit'); sys.path.insert(0, '../k34')
from ctk import cores_upto, from_abacus, rvec, pvec
n = int(sys.argv[1]); p = pvec(n); t = p[n] // 125
src = open('../k34/cell_cert_planes.py').read()
# reuse construction of M, K, planes
ns = {}
code = src.split('cnt = 0; worst')[0].replace('n = int(sys.argv[1])', f'n = {n}')
exec(code, ns)
M, K, planes = ns['M'], ns['K'], sorted(ns['planes'])
Mi = M.astype(np.int64)
stats = Counter(); minnz = 10**9
for b1, b2 in planes:
    g = (K @ np.array(b1) % 5) * 5 + (K @ np.array(b2) % 5)
    G = np.zeros((3125, 25), dtype=np.int64); G[np.arange(3125), g] = 1
    C = (Mi @ G).ravel(); C = C[C > 0]
    nz = int((C % 5 != 0).sum()); minnz = min(minnz, nz)
    stats[(len(C) // 500) * 500] += 1
print(n, 't mod 5', t % 5, 'min nonzero-residue cells', minnz, 'cells hist', sorted(stats.items())[:10])
