"""k51: come bfixed.py ma sui pezzi di B_fixed per residuo di |k|: {4} (atteso: c1 di GKS), {0,1}, {2,3}, {0,3}, {1,2}.
Statistiche: X(k) = (c1, |k|, l, rank, lambda1), Y(R) = (crank AG, rank, l, lambda1, |R|); forme Z/5-lineari (5^10)."""
import sys, itertools
import numpy as np
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit")
import ctk
Ms = [8, 13, 18, 23, 28]
cores = {}
for s, c in ctk.cores_upto(5, max(Ms)):
    k = list(ctk.from_abacus(list(c), [()] * 5, 5)); r = ctk.rvec(k, 5)
    cores.setdefault(s, []).append(((2 * r[1] - r[2] + r[3] - 2 * r[4]), s, len(k), ctk.rank(k), k[0] if k else 0))
parts = {m: [(ctk.ag_crank(list(l)), ctk.rank(list(l)), len(l), l[0] if l else 0, m) for l in ctk.parts(m)] for m in range(max(Ms) + 1)}
coefs = np.array(list(itertools.product(range(5), repeat=10)), dtype=np.int64)[1:]
for piece in [(4,), (0, 1), (2, 3), (0, 3), (1, 2)]:
    alive = np.ones(len(coefs), bool); sizes = []
    for M in Ms:
        rows = [x + y for m in range(M + 1) if m % 5 in piece for x in cores.get(m, []) for y in parts[M - m]]
        D = np.array(rows, dtype=np.int64) % 5; n = len(D); sizes.append(n)
        if n % 5: alive[:] = False; break
        idx = np.nonzero(alive)[0]
        for st in range(0, len(idx), 20000):
            ch = idx[st:st + 20000]; V = (D @ coefs[ch].T) % 5
            ok = np.ones(len(ch), bool)
            for v in range(5): ok &= (V == v).sum(0) == n // 5
            alive[ch] = ok
    ex = coefs[alive][:3].tolist()
    print(f"pezzo |k| mod 5 in {piece}: taglie {sizes}, forme vive a tutti gli M: {alive.sum()} {ex}", flush=True)
