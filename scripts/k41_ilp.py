"""Fallback ESATTO (ILP, HiGHS via scipy.milp) per le coppie/terne di coordinate che il
DFS di k41.c lascia UNDECIDED. Feasibility del 5-coloring bilanciato within-cell.
Variabili binarie z[y,v] (y in 0..NY-1 valori, v in 0..4 colori): sum_v z[y,v]=1;
per ogni cella C e colore v: sum_y M[C][y] z[y,v] = q. Infeasible = nessuna g.

Uso: uv run --with scipy,numpy k41_ilp.py H.bin "c1,c2" ["m2,m4" ...]
(coordinate per nome fra c1..c4,m0..m4)
"""
import numpy as np, sys, itertools
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

POW9 = 5**9
labels = ["c1","c2","c3","c4","m0","m1","m2","m3","m4"]
path = sys.argv[1]
H = np.fromfile(path, dtype=np.uint32).reshape(25, POW9).astype(np.int64)
cell = int(H[0].sum()); q = cell // 5
dig = np.zeros((POW9, 9), dtype=np.int64)
tmp = np.arange(POW9)
for p in range(8, -1, -1):
    dig[:, p] = tmp % 5; tmp //= 5

if sys.argv[2] == "allk":
    K = int(sys.argv[3])
    specs = [",".join(labels[p] for p in c) for c in itertools.combinations(range(9), K)]
else:
    specs = sys.argv[2:]

n_inf = n_feas = n_other = 0
for spec in specs:
    coords = [labels.index(s) for s in spec.split(",")]
    k = len(coords); NY = 5**k
    key = np.zeros(POW9, dtype=np.int64)
    for p in coords:
        key = key * 5 + dig[:, p]
    M = np.zeros((25, NY), dtype=np.int64)
    for C in range(25):
        M[C] = np.bincount(key, weights=H[C], minlength=NY).astype(np.int64)
    nvar = NY * 5                      # z[y,v] = idx y*5+v
    # vincolo 1: sum_v z[y,v] = 1  (NY righe)
    A1 = lil_matrix((NY, nvar))
    for y in range(NY):
        for v in range(5):
            A1[y, y*5+v] = 1
    c1 = LinearConstraint(A1.tocsr(), 1, 1)
    # vincolo 2: sum_y M[C,y] z[y,v] = q  (25*5 righe)
    A2 = lil_matrix((25*5, nvar))
    b = np.full(25*5, q, dtype=float)
    for C in range(25):
        for v in range(5):
            r = C*5+v
            for y in range(NY):
                if M[C, y]:
                    A2[r, y*5+v] = M[C, y]
    c2 = LinearConstraint(A2.tocsr(), b, b)
    res = milp(c=np.zeros(nvar), constraints=[c1, c2],
               integrality=np.ones(nvar), bounds=Bounds(0, 1))
    name = "(" + ",".join(labels[p] for p in coords) + ")"
    # status 2 = infeasible; 0 = optimal (feasible)
    if res.success:
        verdict = "FEASIBLE"; n_feas += 1
    elif res.status == 2:
        verdict = "infeasible"; n_inf += 1
    else:
        verdict = f"status={res.status}"; n_other += 1
    print(f"{name:20s} milp: {verdict}", flush=True)

print(f"\nTOT k={len(coords)}: {len(specs)} sottoinsiemi -> infeasible={n_inf} FEASIBLE={n_feas} altro={n_other}", flush=True)
if n_feas:
    print("ATTENZIONE: trovata g within-cell equidistribuita -> candidata terza coordinata!")
elif n_other == 0:
    print(f"ESAURITO (ILP): nessuna funzione di {len(coords)} coordinate di profondita' 1 e' within-cell equidistribuita (n=74)")
