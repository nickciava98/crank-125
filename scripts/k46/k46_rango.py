"""Struttura delle righe (celle) delle marginali: quali celle di Garvan hanno la stessa distribuzione."""
import sys
import numpy as np
import k46_ilp as I
for path in sys.argv[1:]:
    q, S = I.load(path)
    print(path, "q =", q)
    groups = {}
    for name, cs in [("d2 singole", [(i,) for i in range(9, 19)]), ("m singole", [(i,) for i in range(4, 9)]),
                     ("c singole", [(i,) for i in range(0, 4)])]:
        for c in cs:
            M = S[1][I.SUB[1].index(c)]
            classes = {}
            for C in range(25):
                classes.setdefault(tuple(M[C]), []).append(C)
            print(f"  {I.LAB[c[0]]}: {len(classes)} distribuzioni distinte fra 25 celle; classi: "
                  + " ".join("{" + ",".join(map(str, v)) + "}" for v in classes.values()))
    for spec in ["r0,r1,r2", "m0,m1,m2", "c1,m0,m1", "r0,g0,m0"]:
        c = tuple(I.LAB.index(s) for s in spec.split(","))
        M = S[3][I.SUB[3].index(c)]
        print(f"  ({spec}) rango {np.linalg.matrix_rank(M.astype(float))}, righe distinte {len({tuple(r) for r in M})}")
