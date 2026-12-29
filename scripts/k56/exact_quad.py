"""k56: decisione ESATTA di L14-quad(b): statistiche t = x_i x_j + a.x (mod 5), i <= j (45 monomi), a in (Z/5)^9
qualunque (anche 0). Basta il coefficiente 1 davanti al monomio: alpha*t ha le stesse fibre di t. Per ogni monomio
e cella si calcola G(a) = sum_x H(x) y^{x_i x_j + a.x} in Z[y]/(y^5 - 1) (istogramma 'torto' di partenza).
Uso: exact_quad.py H74.bin -> per ogni monomio il margine esatto min_a max_cella (max N_j - min N_j)."""
import sys, itertools
import numpy as np
P9 = 5 ** 9
X = np.array(list(itertools.product(range(5), repeat=9)), np.int64)  # ordine base 5, coordinata 0 piu' significativa


def fibres_start(A):
    for k in range(9):
        out = np.zeros_like(A)
        for a in range(5):
            ia = [slice(None)] * 10; ia[k] = a
            for x in range(5):
                ix = [slice(None)] * 10; ix[k] = x
                out[tuple(ia)] += np.roll(A[tuple(ix)], (a * x) % 5, axis=-1)
        A = out
    return A.reshape(P9, 5)


H = np.fromfile(sys.argv[1], dtype=np.uint32).reshape(25, P9).astype(np.int64)
names = ["c1", "c2", "c3", "c4", "m0", "m1", "m2", "m3", "m4"]
tot_good = 0
for i in range(9):
    for j in range(i, 9):
        q = (X[:, i] * X[:, j]) % 5
        worst = np.zeros(P9, np.int64)
        for c in range(25):
            A = np.zeros((P9, 5), np.int64)
            A[np.arange(P9), q] = H[c]
            F = fibres_start(A.reshape((5,) * 9 + (5,)))
            assert (F.sum(1) == H[c].sum()).all()
            worst = np.maximum(worst, F.max(1) - F.min(1))
        g = int((worst == 0).sum())
        tot_good += g
        print(f"monomio {names[i]}*{names[j]}: forme equidistribuite in ogni cella {g}, margine esatto {int(worst.min())}",
              flush=True)
print("TOTALE forme quadratiche (45 monomi x 5^9 completamenti) equidistribuite in ogni cella:", tot_good)
