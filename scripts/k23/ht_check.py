"""Proposition H_t (i), numerical check.  t = 5: the piecewise statistic
  m = |Q| not 0 mod 5: (crank_GKS(core), m^-1 * sum i|Q_i| mod 5);  m = 0 mod 5: (crank core, crank gamma core)
is equidistributed in (Z/5)^2 on P_n, n = 24, 49, 74, 99 (law exact through Bijection 1).
t = 7, 11: the pieces with t not dividing m are equidistributed in (Z/t)^2 (the piece t | m needs a crank on t-cores)."""
import sys
from collections import Counter
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, core_weight_law, gks_crank
from theta_iter import nvec, crank, thetas

N = 99
cores = {}
for size, c in cores_upto(5, N):
    cores.setdefault(size, set()).add(nvec(from_abacus(list(c), [()] * 5, 5)))
gamma = {}
for m in range(0, (N - 4) // 5 + 1):
    for v in cores.get(m, ()):
        for w in thetas(v):
            gamma[w] = v
def f5(kap, s, w):
    v = nvec(kap)
    if s % 5:
        return (crank(v), w * pow(s, -1, 5) % 5)
    return (crank(v), crank(gamma[v]))
for n in (24, 49, 74, 99):
    law = core_weight_law(n, 5, f5)
    print(f"t=5 n={n}: {len(law)} classes, sizes {sorted(set(law.values()))}", flush=True)
for t, ns in ((7, (47, 96)), (11, (116,))):
    for n in ns:
        def ft(kap, s, w):
            return (gks_crank(kap, t), w * pow(s, -1, t) % t) if s % t else None
        law = core_weight_law(n, t, ft)
        piece0 = law.pop(None, 0)
        print(f"t={t} n={n}: pieces t|m: {piece0} partitions ({piece0 % (t*t)} mod {t*t}); pieces t∤m: "
              f"{len(law)} classes, sizes {sorted(set(law.values()))}", flush=True)
