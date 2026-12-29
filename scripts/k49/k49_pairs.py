"""k49: g(C, y) arbitraria (anche per cella) di una coppia delle 10 statistiche GKS-ricorsive: esiste una cella senza
partizione dei 25 valori in 5 classi di peso |C|/5?  Input k49/pair_<n>.bin di k49_gks2."""
import itertools
import sys
import numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/scripts/k46"))
from k46_percella import partition5
LAB = [f"kap{k}" for k in range(5)] + [f"mu{k}" for k in range(5)]
d = np.fromfile(sys.argv[1], dtype=np.int64); CT = d[:25]; S2 = d[25:].reshape(45, 25, 25)
assert (CT == CT[0]).all() and CT[0] % 5 == 0 and all((S2[i].sum(1) == CT).all() for i in range(45))
q = CT[0] // 5; tally = {}
for si, c in enumerate(itertools.combinations(range(10), 2)):
    v = "FEASIBLE in ogni cella"
    for C in range(25):
        r = partition5(S2[si][C].tolist(), q)
        if r is False: v = f"infeasible (cella {C})"; break
        if r is None: v = "non deciso"
    tally[v.split()[0]] = tally.get(v.split()[0], 0) + 1
    print(f"({LAB[c[0]]},{LAB[c[1]]}) {v}")
print(f"{sys.argv[1]}: |C| = {CT[0]}; TOT coppie: {tally}")
