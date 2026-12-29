"""k46: L14-fun2 sulle sole 10 coordinate di profondità 2 a n dato (file marg_<n>.bin di k46_marg, anche n = 124):
g(C, y) libera cella per cella, y = coppia di coordinate; e controllo del Lemma Sigma sulle marginali (righe uguali
fra celle con lo stesso c2)."""
import itertools
import sys
import numpy as np
from k46_percella import partition5
LAB = ["r0", "r1", "r2", "r3", "r4", "g0", "g1", "g2", "g3", "g4"]
d = np.fromfile(sys.argv[1], dtype=np.int64)
tot = d[:25]; q = tot[0] // 5
assert (tot == tot[0]).all() and tot[0] % 5 == 0
S1 = d[25:25 + 1250].reshape(10, 25, 5)
S2 = d[25 + 1250:25 + 1250 + 45 * 625].reshape(45, 25, 25)
sig = all((S1[i][C] == S1[i][C % 5]).all() for i in range(10) for C in range(25)) and \
      all((S2[i][C] == S2[i][C % 5]).all() for i in range(45) for C in range(25))
print(f"{sys.argv[1]}: |C| = {tot[0]}, q = {q}; marginali uguali fra celle con lo stesso c2 (Lemma Sigma): {sig}")
tally = {}
for si, c in enumerate(itertools.combinations(range(10), 2)):
    M = S2[si]; v = "FEASIBLE"
    for C in range(25):
        r = partition5(M[C].tolist(), q)
        if r is False: v = f"infeasible (cella {C})"; break
        if r is None: v = "non deciso"
    tally[v.split()[0]] = tally.get(v.split()[0], 0) + 1
    print(f"({LAB[c[0]]},{LAB[c[1]]}) {v}", flush=True)
print("TOT k=2, g(C,y):", tally)
