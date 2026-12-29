"""k56: intersezione su piu' n delle forme lineari a.x equidistribuite dentro ogni cella di GKS (controllo positivo
5 -> 25 della famiglia di L14-lin). Uso: gks_multi.py H24.bin H49.bin H74.bin [H99.bin]"""
import sys
import numpy as np
P9 = 5 ** 9
exec(open(__file__.rsplit("/", 1)[0] + "/gks_cells.py").read().split("H = np.fromfile")[0].split("P9 = 5 ** 9")[1])
inter = None
for path in sys.argv[1:]:
    H = np.fromfile(path, dtype=np.uint32).reshape(5, 5, P9).astype(np.int64)
    G = H.sum(1)
    worst = np.zeros(P9, np.int64)
    for g in range(5):
        F = fibres(G[g])
        worst = np.maximum(worst, F.max(1) - F.min(1))
    ok = worst == 0
    ok[0] = False
    inter = ok if inter is None else inter & ok
    print(path, "celle GKS", G.sum(1).tolist(), "forme buone", int(ok.sum()), "intersezione finora", int(inter.sum()), flush=True)
idx = np.nonzero(inter)[0]
forms = [dec(int(i)) for i in idx]
print("forme valide a tutti gli n dati:", len(forms))
mu = (0, 0, 0, 0, 0, 1, 2, 3, 4)
print("mu = sum i m_i fra queste:", mu in forms)
supp = sorted(set(tuple(int(v != 0) for v in f) for f in forms))
print("supporti (c1..c4, m0..m4) che compaiono:", supp[:20])
onlym = [f for f in forms if f[:4] == (0, 0, 0, 0)]
print("forme nelle sole taglie m:", len(onlym), "esempi", onlym[:10])
