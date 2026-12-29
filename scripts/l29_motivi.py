# Punto 4, famiglia R: s(w) = r(Psi(w)) + sum_p c_p . #p(w) mod 5, con r in {crank AG, rank, kappa GKS} (classi
# uguali sulle partizioni di 5k+4) e p i motivi di discesa locale (x, y), x > y, x <= 4: due code consecutive di
# lunghezze b_i = x, b_{i+1} = y (cioe' il fattore 2 1^x 2 1^y 2, o 2 1^x 2 1^y alla fine). Sulle ordinate i motivi
# valgono 0, quindi s(Phi(lambda)) = r(lambda) e la somma su E_n e' la somma su W_n: la famiglia e' del tipo
# «crank esteso alle parole». FFT su (Z/5)^10 per ogni r, n = 14..34.
# Uso: l29_motivi.py [processi]
import os
import sys
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from l26_feat import comps, prefixes, pstats  # noqa: E402

PAT = [(x, y) for x in range(1, 5) for y in range(x)]


def feat(w):
    i = w.find('2')
    a = len(w) if i < 0 else i
    b = [] if i < 0 else [len(x) for x in w[i + 1:].split('2')]
    if all(b[k] <= b[k + 1] for k in range(len(b) - 1)):
        return None
    lam = tuple(sorted([1] * a + [x + 2 for x in b], reverse=True))
    cP, rP, kP = pstats(lam)
    v = [0] * len(PAT)
    for k in range(len(b) - 1):
        if b[k] <= 4 and b[k + 1] < b[k]:
            v[PAT.index((b[k], b[k + 1]))] += 1
    return [cP % 5, rP % 5, kP % 5] + [x % 5 for x in v]


def work(args):
    n, pre = args
    out = [f for f in (feat(pre + r) for r in comps(n - sum(map(int, pre)))) if f is not None]
    return np.array(out, dtype=np.uint8).reshape(-1, 3 + len(PAT))


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    alive = {r: None for r in range(3)}
    with Pool(procs) as pool:
        for n in (14, 19, 24, 29, 34):
            X = np.concatenate(pool.map(work, [(n, p) for p in prefixes(n, min(10, n - 2))], chunksize=1))
            for r in range(3):
                cols = X[:, 3:].astype(np.int64)
                idx = np.ravel_multi_index(cols.T, (5,) * len(PAT))
                # peso zeta^{r(Psi w)} su ogni parola
                wts = np.exp(2j * np.pi * X[:, r] / 5)
                H = np.bincount(idx, weights=wts.real, minlength=5 ** len(PAT)) + \
                    1j * np.bincount(idx, weights=wts.imag, minlength=5 ** len(PAT))
                S = np.fft.ifftn(H.reshape((5,) * len(PAT))) * 5 ** len(PAT)
                ok = np.abs(S) < 1e-6
                alive[r] = ok if alive[r] is None else alive[r] & ok
                print('n =', n, '|E| =', len(X), 'r =', ['crankAG', 'rank', 'kappaGKS'][r], 'nulle:', int(ok.sum()),
                      'vive:', int(alive[r].sum()), flush=True)
    for r in range(3):
        for f in np.argwhere(alive[r])[:10]:
            print('VIVA r =', r, dict(zip(PAT, f.tolist())))
