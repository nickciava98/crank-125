"""Somme di caratteri come elementi di Z[Z/5] (vettori di 5 interi); uguaglianza in Z[w] <=> differenza costante."""
import json
from common import *

KMAX = 40
NMAX = 5 * KMAX + 4
cores = cores_by_size(NMAX)
p = partitions_count(KMAX)
Cg = core_gf(KMAX)
res = json.load(open("R1_dist.json"))
E = {1: [1, 0, 0, 0, 0], 4: [-1, 0, 0, 0, 0], 2: [1, 0, 1, 1, 0], 3: [0, 1, 0, 0, 1]}


def gmul(u, v):
    r = [0] * 5
    for a in range(5):
        if u[a]:
            for b in range(5):
                r[(a + b) % 5] += u[a] * v[b]
    return r


def is_zero(u):
    return len(set(u)) == 1


def smul(A, B, n):
    R = [[0] * 5 for _ in range(n + 1)]
    for i in range(n + 1):
        if any(A[i]):
            for k in range(n + 1 - i):
                if any(B[k]):
                    x = gmul(A[i], B[k])
                    for t in range(5):
                        R[i + k][t] += x[t]
    return R


bad_a = []
bad_VC = []
VCnonzero = {}
for al in range(1, 5):
    for j in range(1, 5):
        A = [[0] * 5 for _ in range(NMAX + 1)]
        for s, lst in cores.items():
            for c in lst:
                A[s][(al * Q(c)) % 5] += 1
        psi = {}
        for r in (1, 2, 3, 4):
            v = [0] * 5
            for u in range(5):
                v[(j * u) % 5] += E[r][u]
            psi[r] = v
        B = [[0] * 5 for _ in range(NMAX + 1)]
        for t in range(1, NMAX + 1):
            if t % 5 == 0:
                continue
            for k in range(1, t + 1):
                if t % k == 0:
                    B[t] = [x + y for x, y in zip(B[t], psi[k % 5])]
        AB = smul(A, B, NMAX)
        V = [AB[5 * M + 4] for M in range(KMAX + 1)]
        P = [[x, 0, 0, 0, 0] for x in p]
        Cs = [[x, 0, 0, 0, 0] for x in Cg]
        VP = smul(V, P, KMAX)
        VC = smul(V, Cs, KMAX)
        for K in range(KMAX + 1):
            direct = res[str(K)]["pairs"][f"{al},{j}"]
            if not is_zero([a - b for a, b in zip(direct, VP[K])]):
                bad_a.append((al, j, K))
            z = is_zero(VC[K])
            if K % 5 in (2, 3, 4) and not z:
                bad_VC.append((al, j, K))
            if K % 5 in (0, 1) and not z:
                VCnonzero.setdefault(K, 0)
                VCnonzero[K] += 1
print("(a) discordanze somma diretta vs [q^K]V*P, K<=40, 16 coppie:", bad_a)
print("[q^K]V*C != 0 per K = 2,3,4 mod 5 (K<=40):", bad_VC)
print("[q^K]V*C != 0 per K = 0,1 mod 5: numero di coppie per K:", VCnonzero)
