# Punto 4, ricerca esaustiva: s = f . v(w) mod 5 con v le colonne di l26 (finestra one-hot + 6 statistiche scelte fra
# le altre 18), FFT su (Z/5)^10 per n = 14, 19, 24, 29 (le f vive su n restano per l'n successivo).
# Uso: l27_fft.py [processi]   ->  stampa le famiglie con f vive fino a n = 29 e il totale delle statistiche provate.
import itertools
import os
import sys
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from l26_feat import COLS  # noqa: E402

NS = [14, 19, 24, 29]
M = {}


def load():
    for n in NS:
        M[n] = np.load(os.path.join(HERE, 'dati', 'feat_%d.npy' % n))


def test(cols):
    if not M:
        load()
    alive = None
    for n in NS:
        X = M[n][:, cols].astype(np.int64)
        idx = np.ravel_multi_index(X.T, (5,) * len(cols))
        H = np.bincount(idx, minlength=5 ** len(cols)).reshape((5,) * len(cols)).astype(complex)
        S = np.fft.ifftn(H) * H.size
        ok = np.abs(S) < 1e-6
        ok.flat[0] = False  # f = 0
        alive = ok if alive is None else alive & ok
        if not alive.any():
            return cols, n, []
    return cols, None, [f.tolist() for f in np.argwhere(alive)[:5]]


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    base = [0, 1, 2, 3]
    others = list(range(4, len(COLS)))
    groups = [base + list(c) for c in itertools.combinations(others, 6)]
    dead = {}
    with Pool(procs) as pool:
        for cols, n, surv in pool.imap_unordered(test, groups, chunksize=8):
            if surv:
                print('VIVA', [COLS[c] for c in cols], surv, flush=True)
            else:
                dead[n] = dead.get(n, 0) + 1
    print('famiglie', len(groups), 'statistiche per famiglia 5^10 - 1; morte per n:', dead)
