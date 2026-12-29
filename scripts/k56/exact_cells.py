"""k56: decisione ESATTA (interi) del Certificato L14-lin su tutte le 5^9 forme, per ogni cella di Garvan.
Per H: (Z/5)^9 -> Z (istogramma di una cella, da k39.c) calcola per ogni forma a il vettore delle fibre
N_j(a) = #{x : a.x = j} pesato con H, come G(a) = sum_x H(x) y^{a.x} in Z[y]/(y^5 - 1), coordinata per coordinata.
Uso: exact_cells.py H74.bin  -> forme globalmente equidistribuite, forme equidistribuite in ogni cella, margine
esatto (min sulle forme globalmente buone di max sulle celle di max_j N_j - min_j N_j)."""
import sys
import numpy as np
P9 = 5 ** 9


def fibres(h):
    A = np.zeros((5,) * 9 + (5,), np.int64)
    A[..., 0] = h.reshape((5,) * 9)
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
tot = H.sum(1)
print("celle", len(tot), "taglie", sorted(set(tot.tolist())))
G = fibres(H.sum(0))
assert (G.sum(1) == H.sum()).all()
spread_g = G.max(1) - G.min(1)
glob = np.nonzero(spread_g == 0)[0]
glob = glob[glob != 0]
print("forme != 0 equidistribuite globalmente (esatto):", len(glob))
worst = np.zeros(P9, np.int64)
for c in range(25):
    F = fibres(H[c])
    assert (F.sum(1) == tot[c]).all()
    worst = np.maximum(worst, F.max(1) - F.min(1))
good = np.nonzero(worst == 0)[0]
good = good[good != 0]
print("forme != 0 equidistribuite in OGNI cella (esatto):", len(good))
m = worst[glob].min()
arg = glob[worst[glob] == m]
def dec(i):
    d = []
    for _ in range(9):
        d.append(int(i % 5)); i //= 5
    return tuple(reversed(d))
print("margine esatto: min sulle forme globalmente buone di max_cella (max N_j - min N_j) =", int(m),
      "raggiunto da", len(arg), "forme, per esempio", dec(int(arg[0])))
hist = np.bincount(np.minimum(worst[glob], 10000) // 1000)
print("distribuzione del margine (blocchi di 1000) sulle forme globalmente buone:", hist.tolist())
