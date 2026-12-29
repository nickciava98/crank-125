"""k46 (riga 14, giro 52): feasibility, sulle 19 coordinate (c1..c4, m0..m4 di profondità 1 come k39;
r0..r4 = rank(Q^j), g0..g4 = gc3(Q^j) di profondità 2), file m19_<n>.bin di k46_full: ESATTA (ILP HiGHS) del 5-coloring bilanciato dentro le
celle di Garvan per «qualunque funzione g: (Z/5)^k -> Z/5 di k statistiche-base di profondità 2»,
con lo STESSO g a tutti gli n dati (un crank è una regola unica per ogni n della progressione).

z[y,v] binarie, sum_v z[y,v] = 1; per ogni n, cella C, colore v: sum_y M_n[C,y] z[y,v] = |C_n|/5.
Simmetria dei colori: z[y0,0] = 1 per il valore y0 più pesante (senza perdita di generalità).

Uso: uv run --with scipy,numpy k46_ilp.py k m19_74.bin [m19_99.bin ...] [--only r0,r1,g2]
"""
import itertools
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

LAB = ["c1", "c2", "c3", "c4", "m0", "m1", "m2", "m3", "m4",
       "r0", "r1", "r2", "r3", "r4", "g0", "g1", "g2", "g3", "g4"]
NC = len(LAB)


def load(path):
    d = np.fromfile(path, dtype=np.int64)
    tot = d[:25]
    n2, n3 = len(subsets(2)), len(subsets(3))
    o1 = 25 + NC * 125
    o2 = o1 + n2 * 625
    S1 = d[25:o1].reshape(NC, 25, 5)
    S2 = d[o1:o2].reshape(n2, 25, 25)
    S3 = d[o2:o2 + n3 * 25 * 125].reshape(n3, 25, 125)
    assert o2 + n3 * 25 * 125 == len(d)
    assert (tot == tot[0]).all() and tot[0] % 5 == 0
    assert all((S1[i].sum(1) == tot).all() for i in range(NC))
    assert all((S2[i].sum(1) == tot).all() for i in range(n2))
    return tot[0] // 5, {1: S1, 2: S2, 3: S3}


def subsets(k):
    return list(itertools.combinations(range(NC), k))


def solve(k, idx, data):
    NY = 5 ** k
    nvar = NY * 5
    rows = []
    A1 = lil_matrix((NY, nvar))
    for y in range(NY):
        for v in range(5):
            A1[y, y * 5 + v] = 1
    cons = [LinearConstraint(A1.tocsr(), 1, 1)]
    heavy = None
    for q, S in data:
        M = S[k][idx]
        if heavy is None:
            heavy = int(M.sum(0).argmax())
        A2 = lil_matrix((125, nvar))
        for C in range(25):
            for v in range(5):
                for y in np.nonzero(M[C])[0]:
                    A2[C * 5 + v, y * 5 + v] = M[C, y]
        cons.append(LinearConstraint(A2.tocsr(), q, q))
    lb = np.zeros(nvar)
    lb[heavy * 5] = 1
    res = milp(c=np.zeros(nvar), constraints=cons, integrality=np.ones(nvar),
               bounds=Bounds(lb, np.ones(nvar)), options={"time_limit": float(__import__("os").environ.get("K46_TL", "600"))})
    if res.status == 0:
        g = res.x.reshape(NY, 5).argmax(1)
        return "FEASIBLE", g
    if res.status == 2:
        return "infeasible", None
    return f"status={res.status}", None


SUB = {1: subsets(1), 2: subsets(2), 3: subsets(3)}


def main():
    args = sys.argv[1:]
    only = None
    if "--only" in args:
        i = args.index("--only")
        only = [tuple(LAB.index(s) for s in spec.split(",")) for spec in args[i + 1:]]
        args = args[:i]
    k = int(args[0])
    data = [load(p) for p in args[1:]]
    combos = only or subsets(k)
    tally = {}
    for c in combos:
        # sovraccarico: una fibra con > q elementi in una cella esclude ogni g su c
        si = SUB[k].index(c)
        over = any((S[k][si] > q).any() for q, S in data)
        if over:
            verdict, g = "infeasible (sovraccarico)", None
        else:
            verdict, g = solve(k, si, data)
        tally[verdict.split()[0]] = tally.get(verdict.split()[0], 0) + 1
        print(f"({','.join(LAB[i] for i in c)}) {verdict}", flush=True)
        if g is not None:
            np.save(f"g_{'_'.join(LAB[i] for i in c)}_{len(data)}n.npy", g)
    print(f"TOT k={k} n-file={args[1:]}: {tally}", flush=True)


if __name__ == "__main__":
    main()
