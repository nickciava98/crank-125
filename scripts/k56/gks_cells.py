"""k56: controllo positivo del metodo 5 -> 25 per la famiglia lineare. Celle di GKS mod 5 (g1 = prima coordinata di
garvan25 = 2 * crank di GKS) = unione delle 5 celle di Garvan con lo stesso g1 (indice di cella k39: g1*5 + g2).
Si contano le forme a.x, x = (c1..c4, m0..m4) mod 5, equidistribuite dentro ogni cella di GKS (seconda coordinata
lineare) e le coppie (cella di Garvan) x forma, in interi esatti. Uso: gks_cells.py H74.bin"""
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


def dec(i):
    d = []
    for _ in range(9):
        d.append(int(i % 5)); i //= 5
    return tuple(reversed(d))


H = np.fromfile(sys.argv[1], dtype=np.uint32).reshape(5, 5, P9).astype(np.int64)
G = H.sum(1)
print("celle di GKS:", G.sum(1).tolist())
worst = np.zeros(P9, np.int64)
for g in range(5):
    F = fibres(G[g])
    worst = np.maximum(worst, F.max(1) - F.min(1))
good = np.nonzero(worst == 0)[0]
good = good[good != 0]
print("forme != 0 equidistribuite dentro ogni cella di GKS (seconda coordinata lineare):", len(good))
for i in good[:12]:
    print("  ", dec(int(i)))
print("margine esatto min_a max_cella:", int(worst[1:].min()))
