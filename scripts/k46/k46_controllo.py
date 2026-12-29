"""k46: controllo positivo dei due solutori (DFS per cella, ILP congiunto) su istanze costruite FATTIBILI
e sulle stesse perturbate di 1 (infattibili per costruzione: somma di cella non 5q)."""
import random

import numpy as np

import k46_ilp as I
import k46_percella as P

random.seed(52)
ok = True
for trial in range(20):
    q = random.randint(50, 5000)
    w = []
    for _ in range(5):
        parts, r = [], q
        for _ in range(4):
            x = random.randint(0, r); parts.append(x); r -= x
        parts.append(r); w += parts
    random.shuffle(w)
    ok &= P.partition5(w, q) is True
    w2 = list(w); w2[0] += 1; w2[1] -= 1 if w2[1] else 0
    # w2 con somma 5q ma prima componente > q non sempre infattibile: test solo il caso con somma sbagliata
    w3 = list(w); w3[0] += 1
    ok &= P.partition5(w3, q) is False
print("DFS per cella, 20 istanze fattibili e 20 infattibili:", ok)

# ILP: un g nascosto su 25 valori, 25 celle; M costruito in modo che g sia bilanciato
rng = np.random.default_rng(52)
g = rng.integers(0, 5, 25); g[:5] = np.arange(5)
M = np.zeros((25, 25), dtype=np.int64)
for C in range(25):
    for v in range(5):
        ys = np.nonzero(g == v)[0]
        cut = np.sort(rng.integers(0, 1000, len(ys) - 1))
        M[C, ys] = np.diff(np.concatenate([[0], cut, [1000]]))
q = 1000
S = {2: M[None, :, :]}
v1, gg = I.solve(2, 0, [(q, S)])
print("ILP su istanza con g nascosto:", v1, "g ritrovato bilanciato:",
      gg is not None and all((M[C][gg == v].sum() == q) for C in range(25) for v in range(5)))
M2 = M.copy(); M2[0, 0] += 1; M2[0, 1] -= 1
same = g[0] == g[1]
v2, _ = I.solve(2, 0, [(q, {2: M2[None]})])
print("ILP su istanza perturbata (g[0]==g[1]:", same, "):", v2)
