"""Row 10, depth 4 (known cranks + 2): decision trees of CASE nodes over the atoms
  s mod t (quotient size), w = sum i m_i mod t, c = GKS crank of the core (a LIN value),
with LIN leaves in (Z/t)^k on the data (r(core) mod t, w) ('rw' mode of run_pl).  Depth: LIN = 1, each CASE + 1;
three atoms give trees of depth <= 4 (an atom used twice on a path splits nothing).  Semantics 'a tratti
bilanciati' (the class of GKS and Garvan): a tree is a crank iff on every leaf the LIN is equidistributed.
A leaf is a cylinder (values of the atoms on its path); Good(leaf) = some k-dim subspace of the Fourier zeros of the
leaf table, rechecked exactly (subsp.zero_subspaces).  A tree exists iff Tree(root) by the recursion
Tree(cyl) = Good(cyl) or exists atom a not in cyl with Tree(cyl + (a = v)) for every value v.
Usage: tree_search.py t k n [n ...]  (a tree must be good at every n, with the same shape)"""
import sys, time, itertools
from functools import lru_cache
import numpy as np
from run_pl import tables
from subsp import zero_subspaces
from ctk import GKS_R
t, k = int(sys.argv[1]), int(sys.argv[2]); ns = [int(x) for x in sys.argv[3:]]
ATOMS = ('s', 'w', 'c')
t0 = time.time()
good = {}
for n in ns:
    tabs = tables(t, n, 'rw')                       # piece s -> array (t,)*(t+1): r_0..r_{t-1}, w
    grid = np.indices((t,) * (t + 1))
    cval = sum(a * grid[i] for i, a in enumerate(GKS_R[t])) % t
    wval = grid[t]
    def leaf_table(cyl):
        d = dict(cyl)
        T = sum(tabs[j] for j in range(t) if d.get('s', j) == j)
        mask = np.ones(T.shape, dtype=bool)
        if 'w' in d: mask &= wval == d['w']
        if 'c' in d: mask &= cval == d['c']
        return np.where(mask, T, 0)
    cyls = [tuple(sorted(zip(S, v))) for r in range(len(ATOMS) + 1) for S in itertools.combinations(ATOMS, r)
            for v in itertools.product(range(t), repeat=r)]
    for cyl in cyls:
        T = leaf_table(cyl)
        tot = int(T.sum())
        if tot % t ** k:
            ok = False; info = 'size %d not divisible by %d' % (tot, t ** k)
        else:
            R, free, dmax, bases = zero_subspaces(T, t, k)
            ok = any(o for _, o in bases); info = 'max dim %d, %d subspaces, %d exact' % (dmax, len(bases), sum(o for _, o in bases))
        good[(n, cyl)] = ok
        print(f"n={n} leaf {dict(cyl)}: |leaf|={tot} {info} -> {'GOOD' if ok else 'no'} [{time.time() - t0:.0f}s]", flush=True)

@lru_cache(None)
def tree(cyl):
    if all(good[(n, cyl)] for n in ns): return True
    used = {a for a, _ in cyl}
    for a in ATOMS:
        if a in used: continue
        if all(tree(tuple(sorted(cyl + ((a, v),)))) for v in range(t)): return True
    return False
print("good leaves at all n:", sum(all(good[(n, c)] for n in ns) for c in {c for _, c in good}), flush=True)
def show(cyl, ind=""):
    if all(good[(n, cyl)] for n in ns): print(ind + "LIN on", dict(cyl)); return
    used = {a for a, _ in cyl}
    for a in ATOMS:
        if a not in used and all(tree(tuple(sorted(cyl + ((a, v),)))) for v in range(t)):
            print(ind + "CASE", a, "on", dict(cyl))
            for v in range(t): show(tuple(sorted(cyl + ((a, v),))), ind + "  ")
            return
print("TREE EXISTS" if tree(()) else "NO TREE of depth <= 4 over (s, w, c) with balanced LIN leaves", flush=True)
if tree(()): show(())
