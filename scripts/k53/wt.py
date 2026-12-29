"""k53: dalla 5-dissezione C_r = c_r q^r R^(r-4) Phi (mod 5), c = (1,1,2,3), ogni nodo (r, s_0..s_4) di X' vale
prod c * F_T(S) (mod 5) con T = r + sum s (somma intera, 4, 9 o 14). Pesi W_T = sum dei prod c sui nodi con somma T,
e verifica: X'_S = sum_T W_T F_T(S) (mod 5), F_T(S) = conteggio di un nodo campione diviso il suo prod c."""
import itertools, sys
L = 160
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
Cr = [[C[m] if m % 5 == r else 0 for m in range(L+1)] for r in range(5)]
c = [1, 1, 2, 3]
W = {}; nodes = {}
for prof in itertools.product(range(4), repeat=6):
    r, s = prof[0], prof[1:]
    if (r + sum(s)) % 5 != 4 or sum(i*s[i] for i in range(5)) % 5: continue
    T = sum(prof); w = 1
    for x in prof: w *= c[x]
    W[T] = W.get(T, 0) + w; nodes.setdefault(T, []).append(prof)
print("W_T mod 5:", {T: W[T] % 5 for T in sorted(W)}, " nodi per T:", {T: len(nodes[T]) for T in sorted(nodes)})
def cnt(prof):
    g = Cr[prof[0]]
    for x in prof[1:]: g = mul(g, Cr[x])
    return g
# verifica della forma prod c * F_T su tutti i nodi (mod 5)
F = {}; bad = 0
for T, ns in nodes.items():
    ref = cnt(ns[0]); wr = 1
    for x in ns[0]: wr *= c[x]
    F[T] = [(ref[S] * pow(wr, -1, 5)) % 5 for S in range(L+1)]
    for prof in ns[:40]:
        g = cnt(prof); w = 1
        for x in prof: w *= c[x]
        bad += sum((g[S] - w * F[T][S]) % 5 != 0 for S in range(L+1))
print("violazioni della forma prod c * F_T (40 nodi per T):", bad)
for S in range(4, L+1, 5):
    print(S, {T: F[T][S] for T in sorted(F)}, "X' =", sum(W[T] * F[T][S] for T in F) % 5)
