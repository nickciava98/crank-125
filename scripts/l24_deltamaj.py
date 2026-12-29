# Punto 4, famiglia D: s(w) = c . (maj(w) - maj(Phi(Psi(w)))) + f . I(Psi(w)) mod 5 su E_n: lo spostamento di maj
# rispetto alla parola ordinata con le stesse parti, piu' invarianti (crank, rank, ...) della partizione.
# Uso: l24_deltamaj.py n1 n2 ...
import sys

import numpy as np

sys.path.insert(0, '../ramo-B')
from fam import parts  # noqa: E402
from l21_mahon import invariants  # noqa: E402
from l23_majparole import dist as dist_maj  # noqa: E402

Z = np.exp(2j * np.pi / 5)


def dist(lam):
    a = lam.count(1)
    tails = sorted(x for x in lam if x >= 2)
    t = len(tails)
    o = (t * (a + 1) + sum((t - 1 - i) * c for i, c in enumerate(tails))) % 5
    d = dist_maj(lam)  # gia' senza la parola ordinata
    return [d[(i + o) % 5] for i in range(5)]  # distribuzione di maj - o


def run(ns, keys, c):
    k = len(keys)
    alive = None
    for n in ns:
        H = np.zeros((5,) * k, dtype=complex)
        for lam in parts(n):
            d = dist(lam)
            if not any(d):
                continue
            I = invariants(lam)
            H[tuple(I[x] % 5 for x in keys)] += sum(d[i] * Z ** (c * i % 5) for i in range(5))
        S = np.fft.ifftn(H) * 5 ** k
        ok = np.abs(S) < 1e-6
        alive = ok if alive is None else alive & ok
        print('c =', c, 'n =', n, 'nulle:', int(ok.sum()), 'vive:', int(alive.sum()), flush=True)
    return alive


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1:]] or [9, 14, 19, 24, 29]
    keys = ['a', 't', 'L', 'rank', 'crankAG', 'dist', 'distT', 'minT', 'm2']
    for c in (1, 2):
        alive = run(ns, keys, c)
        for f in np.argwhere(alive)[:10]:
            print(dict(zip(keys, f.tolist())))
