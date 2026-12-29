"""k62: tutte le 20 forme a × j = 1..4 su tutti i K <= KMAX: EQUI ai bersagli (K ≡ 2, 3, 4 mod 5)? e fuori?"""
import sys
from r1_fast import neck_law, core_law, tau_count
from ctk import cores_upto
KMAX = int(sys.argv[1]); NMAX = 5*KMAX + 4
A = [(0,4,2,4),(1,0,2,2),(1,1,0,3),(1,3,1,0),(1,4,4,1),(2,0,4,4),(2,1,2,0),(2,2,0,1),(2,3,3,2),(3,0,1,1),(0,1,3,1),(3,2,2,3),(3,3,0,4),(3,4,3,0),(4,0,3,3),(4,1,1,4),(0,2,1,2),(4,2,4,0),(4,4,0,2),(0,3,4,3)]
NL = neck_law(NMAX); F = tau_count(NMAX//5); cores = cores_upto(5, NMAX)
def LBj(j):
    LB = [[0]*5 for _ in range(NMAX+1)]
    for n in range(1, NMAX+1):
        for k in range(1, NMAX//n + 1):
            if (n*k) % 5: 
                for v in range(5): LB[n*k][(j*v) % 5] += NL[k][v]
    return LB
LBs = {j: LBj(j) for j in range(1, 5)}
res = {}
for a in A:
    LA = [[0]*5 for _ in range(NMAX+1)]
    for s, c in cores: LA[s][sum(x*y for x, y in zip(a, c[1:])) % 5] += 1
    for j in range(1, 5):
        LB = LBs[j]
        AB = [[0]*5 for _ in range(NMAX+1)]
        for s1 in range(NMAX+1):
            for u in range(5):
                x = LA[s1][u]
                if not x: continue
                for t in range(NMAX+1-s1):
                    row = LB[t]
                    for v in range(5):
                        if row[v]: AB[s1+t][(u+v) % 5] += x*row[v]
        good = []; bad = []
        for K in range(KMAX+1):
            N = 5*K + 4
            tot = [sum(F[s3]*AB[N-5*s3][u] for s3 in range(N//5+1)) for u in range(5)]
            eq = len(set(tot)) == 1
            (good if eq else bad).append(K)
        tg_bad = [K for K in bad if K % 5 in (2, 3, 4)]
        print(a, j, 'bersagli falliti:', tg_bad, '| EQUI fuori dai bersagli:', [K for K in good if K % 5 in (0, 1)], flush=True)
