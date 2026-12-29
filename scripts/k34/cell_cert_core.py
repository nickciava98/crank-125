"""Row 10, cell certificate on the core/quotient atoms.  Cells of P_n (t = 5):
  rw: (s mod 5, r(core) mod 5, w = sum i m_i mod 5);   rm: (s mod 5, r(core) mod 5, m_0..m_4 mod 5),
with r the GKS r-vector of the 5-core, s the quotient size, m_i the quotient component sizes (laws from
toolkit/run_pl.tables, exact, from the cores and the quotient laws).  A statistic that is a function of the cells is
equidistributed in B classes only if the cells group into B groups of p(n)/B each.  Certificate: a cell larger than
p(n)/B, or a cell whose complement is not a sum of at most 4 other cells (exhaustive when the bound is <= 4).
Usage: cell_cert_core.py B mode n [n ...]"""
import sys, itertools
import numpy as np
sys.path.insert(0, '../../toolkit')
from run_pl import tables
B = int(sys.argv[1]); mode = sys.argv[2]
for n in map(int, sys.argv[3:]):
    tabs = tables(5, n, mode)
    w = sorted((int(v) for T in tabs.values() for v in np.asarray(T).ravel() if v), reverse=True)
    N = sum(w)
    if N % B:
        print(f'n = {n}: p(n) not divisible by {B}'); continue
    t = N // B; res = None
    if w[0] > t:
        res = f'a cell has {w[0]} = {w[0] / t:.4f} t partitions, more than a class'
    else:
        for ci, v in enumerate(w):
            r = t - v
            others = [u for j, u in enumerate(w) if j != ci and u <= r]
            if r == 0 or not others:
                if r and not others:
                    res = f'cell {v}: no other cell fits'; break
                continue
            kmax = r // min(others)
            if kmax > 4:
                continue
            S = set(others); P = {a + b for a, b in itertools.combinations_with_replacement(others, 2)}
            ok = (r in S) or (kmax >= 2 and r in P) or (kmax >= 3 and any(r - a in P for a in others)) \
                or (kmax >= 4 and any(r - s in P for s in P))
            if not ok:
                res = f'cell {v} = {v / t:.4f} t: complement not a sum of at most {kmax} other cells'; break
    print(f'n = {n}, mode {mode}, B = {B}, cells {len(w)}, p(n) = {N}: ' + (('IMPOSSIBLE, ' + res) if res else
          'no certificate'), flush=True)
