"""Scrive, per i sottoinsiemi dati, la matrice M (25 x 5^k) e q in formato gp."""
import sys
import k46_ilp as I
k=int(sys.argv[1]); q,S=I.load(sys.argv[2])
for spec in sys.argv[3:]:
    c=tuple(I.LAB.index(s) for s in spec.split(",")); si=I.SUB[k].index(c)
    M=S[k][si]
    rows=";".join(",".join(str(int(v)) for v in M[C]) for C in range(25))
    print(f'T("{spec}",[{rows}],{int(q)});')
