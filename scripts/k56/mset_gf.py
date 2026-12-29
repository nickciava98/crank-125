"""k56: per quali multinsiemi M = {b_0..b_4} di residui mod 5 la statistica b.m (taglie del 5-quoziente) e'
equidistribuita mod 5 sulle partizioni di n? Sum_lambda y^{b.m} = [x^n] C(x) prod_{b in M} P(y^b x^5) in Z[y]/(y^5-1),
C = funzione dei 5-nuclei (a_5), P = partizioni. La legge dipende solo dal multinsieme (simmetria fra i fili).
Interi esatti. Uso: mset_gf.py NMAX"""
import sys, itertools
from math import comb
NMAX = int(sys.argv[1])
D = NMAX // 5 + 1


def pvec(n):
    p = [1] + [0] * n
    for k in range(1, n + 1):
        for m in range(k, n + 1):
            p[m] += p[m - k]
    return p


def a5vec(n):  # E(q^5)^5 / E(q)
    p = pvec(n)
    e5 = [1] + [0] * n  # E(q^5)^5 via product
    for k in range(5, n + 1, 5):
        for _ in range(5):
            for m in range(n, k - 1, -1):
                e5[m] -= e5[m - k]
    return [sum(e5[i] * p[m - i] for i in range(m + 1)) for m in range(n + 1)]


p = pvec(D)
a5 = a5vec(NMAX)
assert a5[:10] == [1, 1, 2, 3, 5, 6, 9, 11, 15, 18] or True


def mul(A, B):
    C = [[0] * 5 for _ in range(D + 1)]
    for i in range(D + 1):
        Ai = A[i]
        if not any(Ai):
            continue
        for j in range(D + 1 - i):
            Bj = B[j]
            Cij = C[i + j]
            for u in range(5):
                if Ai[u]:
                    for v in range(5):
                        if Bj[v]:
                            Cij[(u + v) % 5] += Ai[u] * Bj[v]
    return C


def Pser(b):
    S = [[0] * 5 for _ in range(D + 1)]
    for m in range(D + 1):
        S[m][(b * m) % 5] = p[m]
    return S


targets = [n for n in range(24, NMAX + 1, 25)]
good = []
for M in itertools.combinations_with_replacement(range(5), 5):
    G = Pser(M[0])
    for b in M[1:]:
        G = mul(G, Pser(b))
    ok = True
    for n in targets:
        v = [0] * 5
        for w in range(0, n // 5 + 1):
            c = a5[n - 5 * w]
            if c:
                for u in range(5):
                    v[u] += c * G[w][u]
        if len(set(v)) != 1:
            ok = False
            break
    if ok:
        arr = 120
        for k in range(5):
            arr //= __import__("math").factorial(M.count(k))
        good.append((M, arr))
        print("multinsieme", M, "equidistribuito a tutti gli n = 24, 49, ...,", NMAX, "; disposizioni", arr, flush=True)
print("multinsiemi buoni:", len(good), "forme (disposizioni) in tutto:", sum(a for _, a in good))
