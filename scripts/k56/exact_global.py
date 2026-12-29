"""k56: decisione esatta dell'equidistribuzione GLOBALE mod 5 di tutte le forme lineari in d coordinate, da un
istogramma globale su (Z/5)^d (uint64, ordine base 5 con la prima coordinata piu' significativa).
Uso: exact_global.py G.bin d  -> forme non nulle uniformi, spread minimo esatto."""
import sys
import numpy as np
path, d = sys.argv[1], int(sys.argv[2])
P = 5 ** d
h = np.fromfile(path, dtype=np.uint64).astype(np.int64)
assert h.size == P
A = np.zeros((5,) * d + (5,), np.int64)
A[..., 0] = h.reshape((5,) * d)
for k in range(d):
    out = np.zeros_like(A)
    for a in range(5):
        ia = [slice(None)] * (d + 1); ia[k] = a
        for x in range(5):
            ix = [slice(None)] * (d + 1); ix[k] = x
            out[tuple(ia)] += np.roll(A[tuple(ix)], (a * x) % 5, axis=-1)
    A = out
F = A.reshape(P, 5)
assert (F.sum(1) == h.sum()).all()
spread = F.max(1) - F.min(1)
spread[0] = -1
good = int((spread == 0).sum())
print(f"totale {int(h.sum())}; forme non nulle equidistribuite globalmente (esatto): {good}; "
      f"spread minimo esatto sulle forme non nulle: {int(spread[1:].min())}")
