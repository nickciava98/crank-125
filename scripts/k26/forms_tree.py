"""Row 10, shape sublanguage at depth 4: atoms A = (lam_1, ell, omega, g) mod 5 (omega = parts 1, g = parts > omega)
and the flag [omega = 0]; programs = decision trees with at most 3 CASE nodes on a path (CASE on the flag or on one
coordinate of A mod 5), leaves LIN in (Z/5)^k on A, balanced semantics.  Depth: LIN = 1, CASE + 1 (rank: 1;
Andrews-Garvan crank: CASE[flag] o LIN, 2).  Law from penum (k02): histogram of (lam_1 mod 5, ell mod 5, omega mod 125,
crank mod 5) over all partitions of n; g = ell if omega = 0, else crank + omega.
Usage: forms_tree.py k n [n ...]  (files forms_<n>.bin)"""
import sys, itertools, time
from functools import lru_cache
import numpy as np
sys.path.insert(0, '../../toolkit')
from subsp import zero_subspaces
t = 5; k = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2:]]
ATOMS = ('f', 0, 1, 2, 3); MAXC = 3
good = {}; t0 = time.time()
for n in ns:
    H = np.fromfile(f'forms_{n}.bin', dtype=np.uint32).reshape(5, 5, 125, 5)
    T = np.zeros((2, 5, 5, 5, 5), dtype=np.int64)            # flag, lam1, ell, omega, g
    for l1, l, om, cr in zip(*np.nonzero(H)):
        f = 1 if om == 0 else 0
        g = l if om == 0 else (cr + om) % 5
        T[f, l1, l, om % 5, g] += int(H[l1, l, om, cr])
    from math import comb
    print(f"n = {n}: {T.sum()} partitions", flush=True)
    cyls = set()
    for r in range(MAXC + 1):
        for S in itertools.combinations(ATOMS, r):
            for v in itertools.product(*[(0, 1) if a == 'f' else range(5) for a in S]):
                cyls.add(tuple(sorted(zip(S, v), key=str)))
    for cyl in cyls:
        d = dict(cyl)
        U = T[d['f']] if 'f' in d else T.sum(axis=0)
        U = U.copy()
        for a in range(4):
            if a in d:
                idx = [slice(None)] * 4; mask = np.zeros(5, bool); mask[d[a]] = True
                sh = [1] * 4; sh[a] = 5
                U = U * mask.reshape(sh)
        tot = int(U.sum())
        if tot == 0 or tot % t ** k: ok = False
        else:
            R, free, dmax, bases = zero_subspaces(U, t, k)
            ok = any(o for _, o in bases)
        good[(n, cyl)] = ok
    print(f"  {len(cyls)} leaves, good: {sum(good[(n, c)] for c in cyls)} [{time.time() - t0:.0f}s]", flush=True)

@lru_cache(None)
def tree(cyl):
    if all(good[(n, cyl)] for n in ns): return True
    if len(cyl) >= MAXC: return False
    used = {a for a, _ in cyl}
    for a in ATOMS:
        if a in used: continue
        if all(tree(tuple(sorted(cyl + ((a, v),), key=str))) for v in ((0, 1) if a == 'f' else range(5))): return True
    return False
def show(cyl, ind=""):
    if all(good[(n, cyl)] for n in ns): print(ind + "LIN on", dict(cyl)); return
    used = {a for a, _ in cyl}
    for a in ATOMS:
        vals = (0, 1) if a == 'f' else range(5)
        if a not in used and len(cyl) < MAXC and all(tree(tuple(sorted(cyl + ((a, v),), key=str))) for v in vals):
            print(ind + "CASE", a, "on", dict(cyl))
            for v in vals: show(tuple(sorted(cyl + ((a, v),), key=str)), ind + "  ")
            return
if tree(()): print("TREE EXISTS"); show(())
else: print(f"NO TREE of depth <= 4 (k = {k})")
