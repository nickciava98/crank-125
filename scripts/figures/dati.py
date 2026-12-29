"""Rigenera i dati della verifica e li salva per i grafici: scarto della somma di caratteri per ogni K."""
import json, numpy as np
KMAX = 150
TMAX = 5 * KMAX + 4
Acnt = np.zeros((TMAX + 1, 5), dtype=np.int64)
BOUND = int((2 * TMAX / 5) ** 0.5) + 2
def cores(idx, ns, s2, lin):
    if idx == 4:
        n4 = -sum(ns); s2f, linf = s2 + n4 * n4, lin + 4 * n4
        size = (5 * s2f) // 2 + linf
        if (5 * s2f) % 2 == 0 and 0 <= size <= TMAX:
            q = (sum((i * i) * v for i, v in enumerate(ns)) + 16 * n4) % 5
            Acnt[size][q] += 1
        return
    for v in range(-BOUND, BOUND + 1):
        cores(idx + 1, ns + [v], s2 + v * v, lin + idx * v)
cores(0, [], 0, 0)
N = np.zeros((TMAX + 1, 5, 5), dtype=np.int64); N[0][0][0] = 1
for i in range(5):
    for t in range(1, TMAX + 1):
        N[t] += np.roll(np.roll(N[t - 1], i, axis=0), (i * i) % 5, axis=1)
neck = np.zeros((TMAX + 1, 5), dtype=np.int64)
for k in range(1, TMAX + 1):
    row = N[k][0].copy()
    if k >= 5: row -= N[k - 5][0]
    neck[k] = row
Bcnt = np.zeros((TMAX + 1, 5), dtype=np.int64)
for k in range(1, TMAX + 1):
    if neck[k].any():
        for t in range(k, TMAX + 1, k):
            if t % 5: Bcnt[t] += neck[k]
JJ = np.zeros((TMAX + 1, 5, 5), dtype=np.int64)
for u in range(5):
    a = Acnt[:, u].astype(np.int64)
    for w in range(5):
        JJ[:, u, w] = np.convolve(a, Bcnt[:, w].astype(np.int64))[:TMAX + 1]
p = [0] * (KMAX + 1); p[0] = 1
for i in range(1, KMAX + 1):
    for t in range(i, KMAX + 1): p[t] += p[t - i]
alpha = j = 1
V = [[0] * 5 for _ in range(KMAX + 1)]
for M in range(KMAX + 1):
    T = 5 * M + 4
    if T > TMAX: break
    for u in range(5):
        for w in range(5):
            c = int(JJ[T][u][w])
            if c: V[M][(alpha * u + j * w) % 5] += c
rows = []
for K in range(KMAX + 1):
    vec = [0] * 5
    for M in range(K + 1):
        pk = p[K - M]
        if pk:
            for z in range(5): vec[z] += V[M][z] * pk
    rows.append({"K": K, "vec": vec, "spread": max(vec) - min(vec), "tot": sum(vec)})
json.dump(rows, open("dati.json", "w"))
print("salvati", len(rows), "valori di K; esempio K=4:", rows[4]["vec"], " K=5:", rows[5]["vec"])
