"""Driver PARALLELO per il test (c) di L14-quad a profondita' 1: per ogni sottoinsieme di
k coordinate fra le 9 cariche abaco (c1..c4,m0..m4), feasibility del 5-coloring bilanciato
within-cell (ILP esatto HiGHS via scipy.milp). Una coordinata-funzione g e' within-cell
equidistribuita mod 5 sse il coloring esiste. Infeasible = nessuna g di quella classe.

Parallelizza sui sottoinsiemi con un processo per core (quota in CPUS_FILE).
Uso: uv run --with scipy,numpy k41_par.py H74.bin k [ncpu]
Uscita: una riga per sottoinsieme + TOT finale (identica a k41_ilp.py, verificabile).
"""
import numpy as np, sys, itertools, os
from multiprocessing import Pool
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

POW9 = 5**9
labels = ["c1","c2","c3","c4","m0","m1","m2","m3","m4"]
path = sys.argv[1]
K = int(sys.argv[2])

def load():
    H = np.fromfile(path, dtype=np.uint32).reshape(25, POW9).astype(np.int64)
    dig = np.zeros((POW9, 9), dtype=np.int64)
    tmp = np.arange(POW9)
    for p in range(8, -1, -1):
        dig[:, p] = tmp % 5; tmp //= 5
    return H, dig

H = dig = q = None
def init():
    global H, dig, q
    H, dig = load()
    cell = int(H[0].sum()); q = cell // 5

def test(coords):
    k = len(coords); NY = 5**k
    key = np.zeros(POW9, dtype=np.int64)
    for p in coords:
        key = key * 5 + dig[:, p]
    M = np.zeros((25, NY), dtype=np.int64)
    for C in range(25):
        M[C] = np.bincount(key, weights=H[C], minlength=NY).astype(np.int64)
    nvar = NY * 5
    A1 = lil_matrix((NY, nvar))
    for y in range(NY):
        for v in range(5):
            A1[y, y*5+v] = 1
    c1 = LinearConstraint(A1.tocsr(), 1, 1)
    A2 = lil_matrix((25*5, nvar)); b = np.full(25*5, q, dtype=float)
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
    if res.success:
        return (name, "FEASIBLE")
    elif res.status == 2:
        return (name, "infeasible")
    return (name, f"status={res.status}")

if __name__ == "__main__":
    ncpu = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    combos = list(itertools.combinations(range(9), K))
    n_inf = n_feas = n_other = 0
    with Pool(ncpu, initializer=init) as pool:
        for name, verdict in pool.imap_unordered(test, combos):
            if verdict == "FEASIBLE": n_feas += 1
            elif verdict == "infeasible": n_inf += 1
            else: n_other += 1
            print(f"{name:20s} milp: {verdict}", flush=True)
    print(f"\nTOT k={K}: {len(combos)} sottoinsiemi -> infeasible={n_inf} FEASIBLE={n_feas} altro={n_other}", flush=True)
    if n_feas:
        print("ATTENZIONE: trovata g within-cell equidistribuita -> candidata terza coordinata!")
    elif n_other == 0:
        print(f"ESAURITO (ILP): nessuna funzione di {K} coordinate di profondita' 1 e' within-cell equidistribuita (n=74)")
