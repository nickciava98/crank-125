"""k53: conteggi delle coppie di 5-nuclei per nodo (|k| mod 5) a totale fissato, classi 2, 3, 4."""
L = 60
def pinv(n):
    p = [0]*(n+1); p[0] = 1
    for k in range(1, n+1):
        for m in range(k, n+1): p[m] += p[m-k]
    return p
def mul(a, b): return [sum(a[i]*b[m-i] for i in range(m+1)) for m in range(len(a))]
P = pinv(L); E = [0]*(L+1); E[0] = 1
for k in range(5, L+1, 5):
    for m in range(L, k-1, -1): E[m] -= E[m-k]
C = P[:]
for _ in range(5): C = mul(C, E)
for m in (12, 13, 14, 22, 27):
    row = [sum(C[a] * C[m-a] for a in range(m+1) if a % 5 == s) for s in range(5)]
    print(m, row)
