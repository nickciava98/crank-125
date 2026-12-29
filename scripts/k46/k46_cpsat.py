"""k46 (riga 14, giro 52): 5-coloring bilanciato dentro le celle di Garvan con CP-SAT (OR-tools).

Classe: g: (Z/5)^k -> Z/5 UNIFORME (non dipende dalla cella né da n), funzione di k delle 19
coordinate di k46_full; la stessa g a tutti gli n dati. Vincoli: x[y,v] booleane, ExactlyOne per y;
per ogni n, cella C, colore v: sum_y M_n[C,y] x[y,v] = |C_n|/5. Simmetria dei colori rotta come in
k46_ilp (il valore più pesante ha colore 0). INFEASIBLE di CP-SAT è una prova (ricerca completa).

Uso: uv run --with ortools,numpy k46_cpsat.py k m19_74.bin [m19_99.bin ...] [--only c1,m0,m1 ...]
Variabili d'ambiente: K46_TL (secondi per sottoinsieme, default 300), K46_W (thread, default 1).
"""
import os
import sys

import numpy as np
from ortools.sat.python import cp_model

import k46_ilp as I

TL = float(os.environ.get("K46_TL", "300"))
WORKERS = int(os.environ.get("K46_W", "1"))


def solve(k, si, data):
    NY = 5 ** k
    m = cp_model.CpModel()
    x = [[m.NewBoolVar(f"x{y}_{v}") for v in range(5)] for y in range(NY)]
    for y in range(NY):
        m.AddExactlyOne(x[y])
    heavy = int(data[0][1][k][si].sum(0).argmax())
    m.Add(x[heavy][0] == 1)
    for q, S in data:
        M = S[k][si]
        rows = {tuple(M[C]): C for C in range(25)}  # celle con la stessa distribuzione: un solo vincolo
        for C in sorted(rows.values()):
            ys = np.nonzero(M[C])[0]
            for v in range(5):
                m.Add(sum(int(M[C, y]) * x[y][v] for y in ys) == int(q))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = TL
    s.parameters.num_workers = WORKERS
    st = s.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        g = np.array([[s.Value(x[y][v]) for v in range(5)] for y in range(NY)]).argmax(1)
        return "FEASIBLE", g
    if st == cp_model.INFEASIBLE:
        return "infeasible", None
    return "non deciso", None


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
        if any((S[k][si] > q).any() for q, S in data):
            verdict, g = "infeasible (sovraccarico)", None
        else:
            verdict, g = solve(k, si, data)
            if g is not None:
                ok = all((S[k][si][C][g == v].sum() == q) for q, S in data for C in range(25) for v in range(5))
                verdict += " (verificata)" if ok else " (VERIFICA FALLITA)"
                np.save(f"g_cpsat_{'_'.join(I.LAB[i] for i in c)}.npy", g)
        key = verdict.split()[0]
        tally[key] = tally.get(key, 0) + 1
        print(f"({','.join(I.LAB[i] for i in c)}) {verdict}", flush=True)
    print(f"TOT k={k} (g uniforme, stessa a {args[1:]}): {tally}", flush=True)


if __name__ == "__main__":
    main()
