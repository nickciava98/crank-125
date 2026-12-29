"""k46: validazione di m19_74.bin (k46_full) contro H74.bin (k39, profondità 1, già validato) su tutte le marginali di
1, 2 e 3 coordinate di profondità 1, e contro marg_74.bin (k46_marg, profondità 2) sulle 10 + 45 + 120 marginali."""
import itertools
import numpy as np
import k46_ilp as I
H = np.fromfile("../H74.bin", dtype=np.uint32).reshape(25, 5**9).astype(np.int64)
q, S = I.load("m19_74.bin")
dig = np.zeros((5**9, 9), dtype=np.int64); t = np.arange(5**9)
for p in range(8, -1, -1): dig[:, p] = t % 5; t //= 5
ok = True; n = 0
for k in (1, 2, 3):
    for c in itertools.combinations(range(9), k):
        key = np.zeros(5**9, dtype=np.int64)
        for p in c: key = key * 5 + dig[:, p]
        M = np.stack([np.bincount(key, weights=H[C], minlength=5**k).astype(np.int64) for C in range(25)])
        ok &= bool((M == S[k][I.SUB[k].index(c)]).all()); n += 1
print(f"profondità 1: {n} marginali (k = 1, 2, 3) uguali a H74.bin: {ok}")
d = np.fromfile("marg_74.bin", dtype=np.int64)
o1 = 25 + 1250; o2 = o1 + 45 * 625
D = {1: d[25:o1].reshape(10, 25, 5), 2: d[o1:o2].reshape(45, 25, 25), 3: d[o2:].reshape(120, 25, 125)}
ok2 = True
for k in (1, 2, 3):
    for si, c in enumerate(itertools.combinations(range(10), k)):
        ok2 &= bool((D[k][si] == S[k][I.SUB[k].index(tuple(9 + x for x in c))]).all())
print("profondità 2: marginali di k46_marg uguali a k46_full (10 + 45 + 120):", ok2)
