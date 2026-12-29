"""k53: conteggio esatto del terminale di A0 ristretto ai nodi scoperti (cover.json) per S = 4 mod 5."""
import json, sys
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
left = [tuple(v) for v in json.load(open(sys.argv[2] if len(sys.argv) > 2 else "k53/cover.json"))["left"]]
cache = {}
def prodc(v):
    key = (v[0],) + tuple(sorted(v[1:]))
    if key not in cache:
        g = Cr[v[0]]
        for x in v[1:]: g = mul(g, Cr[x])
        cache[key] = g
    return cache[key]
out = []
for S in range(4, L+1, 5):
    tot = sum(prodc(v)[S] for v in left)
    out.append((S, tot % 5))
print("S, residuo mod 5:", out)
print("S = 19 mod 25 tutti 0:", all(t == 0 for S, t in out if S % 25 == 19))
