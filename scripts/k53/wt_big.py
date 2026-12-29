"""k53: verifica estesa (mod 5, numpy) di F_9 = 2 F_4 e F_14 = -F_4 (mod 5) per S = 19 (mod 25), con
F_T(S) = conteggio del nodo campione / prod c; nodi campione: T=4 (r,s) = (0,0,0,0,1,3)... presi da wt.py.
Anche l'identita' di forma (ogni nodo = prod c * F_T) su tutti i 164 nodi fino a L."""
import itertools, sys
import numpy as np
L = int(sys.argv[1])
p = np.zeros(L+1, dtype=np.int64); p[0] = 1
for k in range(1, L+1):
    for m in range(k, L+1): p[m] = (p[m] + p[m-k]) % 25
E = np.zeros(L+1, dtype=np.int64); E[0] = 1
for k in range(5, L+1, 5):
    E[k:] = (E[k:] - E[:L+1-k]) % 25
def mul(a, b): return np.convolve(a, b)[:L+1] % 25
C = p.copy()
for _ in range(5): C = mul(C, E)
Cr = [np.where(np.arange(L+1) % 5 == r, C, 0) for r in range(5)]
c = [1, 1, 2, 3]
nodes = {}
for prof in itertools.product(range(4), repeat=6):
    if (sum(prof)) % 5 != 4 or sum(i*prof[1+i] for i in range(5)) % 5: continue
    nodes.setdefault(sum(prof), []).append(prof)
cache = {}
def cnt(prof):
    k = (prof[0],) + tuple(sorted(prof[1:]))
    if k not in cache:
        g = Cr[prof[0]]
        for x in prof[1:]: g = mul(g, Cr[x])
        cache[k] = g
    return cache[k]
F = {}; bad = 0
for T, ns in nodes.items():
    w0 = int(np.prod([c[x] for x in ns[0]]))
    F[T] = (cnt(ns[0]) * pow(w0, -1, 5)) % 5
    for prof in ns:
        w = int(np.prod([c[x] for x in prof]))
        bad += int(((cnt(prof) - w * F[T]) % 5 != 0).sum())
S = np.arange(19, L+1, 25)
r1 = int(((F[9][S] - 2 * F[4][S]) % 5 != 0).sum()); r2 = int(((F[14][S] + F[4][S]) % 5 != 0).sum())
print(f"L={L}: violazioni forma su tutti i 164 nodi: {bad}; S=19 mod 25 ({len(S)} valori): F9-2F4 != 0: {r1}, F14+F4 != 0: {r2}")
# X' mod 5 diretto e mod 25 (quanto vale X'/5 non serve): X' = sum nodi
Xp = sum(cnt(pr) for ns in nodes.values() for pr in ns) % 5
print("X'_S != 0 mod 5 per S = 19 mod 25:", int((Xp[S] != 0).sum()))
