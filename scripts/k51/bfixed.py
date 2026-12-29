"""k51: ricerca di una statistica mod 5 equidistribuita su B_fixed(M) = {(k, R): k 5-nucleo, R partizione, |k| + |R| = M},
M = 5j+3 (n = 125j + 99). Famiglia: t = sum_i a_i X_i(k) + sum_j b_j Y_j(R) mod 5, X in (c1 GKS, |k|, l(k), rank(k),
lambda1(k)), Y in (crank AG, rank, l, lambda1, |R|), coefficienti in Z/5 (5^10 forme), controllo a M = 3, 8, 13, 18, 23."""
import sys, itertools
import numpy as np
from collections import Counter
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit")
import ctk
Ms = [int(x) for x in sys.argv[1:]] or [3, 8, 13, 18, 23]
cores = {}
for s, c in ctk.cores_upto(5, max(Ms)):
    k = list(ctk.from_abacus(list(c), [()] * 5, 5))
    r = ctk.rvec(k, 5)
    X = ((2 * r[1] - r[2] + r[3] - 2 * r[4]), s, len(k), ctk.rank(k), k[0] if k else 0)
    cores.setdefault(s, []).append(X)
parts = {m: [(ctk.ag_crank(list(l)), ctk.rank(list(l)), len(l), l[0] if l else 0, m) for l in ctk.parts(m)] for m in range(max(Ms) + 1)}
data = {}
for M in Ms:
    rows = [x + y for m in range(M + 1) for x in cores.get(m, []) for y in parts[M - m]]
    data[M] = np.array(rows, dtype=np.int64) % 5
    print(f"M={M}: |B_fixed| = {len(rows)} (mod 5 = {len(rows) % 5})", flush=True)
coefs = np.array(list(itertools.product(range(5), repeat=10)), dtype=np.int64)[1:]
alive = np.ones(len(coefs), bool)
for M in Ms:
    D = data[M]; n = len(D)
    if n % 5: print(f"M={M}: non multiplo di 5, salto"); continue
    idx = np.nonzero(alive)[0]
    for st in range(0, len(idx), 20000):
        ch = idx[st:st + 20000]
        V = (D @ coefs[ch].T) % 5
        ok = np.ones(len(ch), bool)
        for v in range(5):
            ok &= (V == v).sum(0) == n // 5
        alive[ch] = ok
    print(f"dopo M={M}: forme vive {alive.sum()}", flush=True)
for c in coefs[alive][:20]: print("  viva:", c.tolist())
