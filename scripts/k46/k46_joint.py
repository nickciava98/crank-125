"""k46 (riga 14, giro 52): g(C, y) che dipende dalla cella di Garvan C, la STESSA regola a più n.

Un crank è una regola unica per ogni n della progressione 125k+99 / 125k+74 / 125k+124: la cella di
Garvan C = (c1g, c2g) e le coordinate y hanno lo stesso significato a ogni n. Per una cella C serve una
partizione dei 5^k valori y in 5 classi con peso |C_n|/5 a ogni n insieme (vettore di pesi). Le celle
sono indipendenti; una cella senza partizione esclude ogni g(C, y) su quel sottoinsieme.
Esatto: ILP HiGHS per cella (z[y,v] binarie, una classe per y, somme per n e colore).

Uso: uv run --with scipy,numpy k46_joint.py k m19_74.bin m19_99.bin [--only c1,m0,m1 ...]
"""
import os
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

import k46_ilp as I

TL = float(os.environ.get("K46_TL", "120"))


def cell_feasible(Ms, qs):
    NY = Ms[0].shape[0]
    nvar = NY * 5
    A1 = lil_matrix((NY, nvar))
    for y in range(NY):
        for v in range(5):
            A1[y, y * 5 + v] = 1
    cons = [LinearConstraint(A1.tocsr(), 1, 1)]
    for M, q in zip(Ms, qs):
        A2 = lil_matrix((5, nvar))
        for v in range(5):
            for y in np.nonzero(M)[0]:
                A2[v, y * 5 + v] = M[y]
        cons.append(LinearConstraint(A2.tocsr(), q, q))
    heavy = int(Ms[0].argmax())
    lb = np.zeros(nvar)
    lb[heavy * 5] = 1
    res = milp(c=np.zeros(nvar), constraints=cons, integrality=np.ones(nvar),
               bounds=Bounds(lb, np.ones(nvar)), options={"time_limit": TL})
    return {0: True, 2: False}.get(res.status)


def main():
    args = sys.argv[1:]
    only = None
    if "--only" in args:
        i = args.index("--only")
        only = [tuple(I.LAB.index(s) for s in spec.split(",")) for spec in args[i + 1:]]
        args = args[:i]
    k = int(args[0])
    data = [I.load(p) for p in args[1:]]
    combos = only or I.subsets(k)
    tally = {}
    for c in combos:
        si = I.SUB[k].index(c)
        verdict, und = "FEASIBLE in ogni cella", 0
        if any((S[k][si] > q).any() for q, S in data):
            verdict = "infeasible (sovraccarico)"
        else:
            # celle in ordine di «difficoltà» presunta: prima quelle con il massimo peso relativo più alto
            order = sorted(range(25), key=lambda C: -max(S[k][si][C].max() / q for q, S in data))
            for C in order:
                r = cell_feasible([S[k][si][C] for q, S in data], [q for q, S in data])
                if r is False:
                    verdict = f"infeasible (cella {C})"
                    break
                if r is None:
                    und += 1
            if verdict.startswith("FEASIBLE") and und:
                verdict = f"non deciso ({und} celle oltre il tempo)"
        key = verdict.split()[0]
        tally[key] = tally.get(key, 0) + 1
        print(f"({','.join(I.LAB[i] for i in c)}) {verdict}", flush=True)
    print(f"TOT k={k} (g(C,y), stessa regola a {args[1:]}): {tally}", flush=True)


if __name__ == "__main__":
    main()
