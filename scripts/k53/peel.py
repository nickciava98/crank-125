"""k53: terminale di A0 senza componenti di taglia = 4 mod 5 (dopo il c1 di GKS sul primo componente di residuo 4).
Conteggi mod 5 per S, totale e per profilo dei residui."""
import sys, itertools
L = int(sys.argv[1]) if len(sys.argv) > 1 else 200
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
# conteggio per profilo (r, s0..s4) con residui in 0..3
from functools import lru_cache
res = {}
for S in (range(4, L+1, 5) if "all" in sys.argv else range(19, L+1, 25)):
    tot = 0; bad = []
    for prof in itertools.product(range(4), repeat=6):
        r, s = prof[0], prof[1:]
        if (r + sum(s)) % 5 != S % 5 or sum(i*s[i] for i in range(5)) % 5: continue
        g = Cr[r]
        for x in s: g = mul(g, Cr[x])
        tot += g[S]
        if g[S] % 5: bad.append((prof, g[S] % 5))
    print(S, "X' mod 5:", tot % 5, "profili non nulli mod 5:", len(bad), bad[:6], flush=True)
