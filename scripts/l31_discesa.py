# Punto 4, famiglia P1 (prima discesa): ogni w in E_n si scrive in un solo modo w = Phi(pi) . 2 1^{c-2} . u, con
# Phi(pi) il tratto ordinato fino alla prima discesa (pi ha parte massima M >= 3), c la coda che scende (2 <= c < M) e
# u una parola vuota o che inizia con 2. Quindi E_n = {(pi, c, u)} e
#   sum_n |E_n| q^n = (1 - q)/(1 - q - q^2) . sum_{M >= 3} q^{M+2} (1 - q^{M-2}) / ((1 - q) (q; q)_M).
# Statistiche: crank, rank, kappa GKS (se la taglia e' = 4 mod 5) di pi + {c}; c, M, |pi|, |u|; maj, n2 e finestra
# di u; FFT su (Z/5)^10 per n = 14..29.
# Uso: l31_discesa.py [processi]
import os
import sys
from functools import lru_cache
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from l26_feat import comps, prefixes, ag_crank  # noqa: E402

COLS = ['crank', 'rank', 'c', 'M', 'pi', 'u', 'maj_u', 'n2_u', 'a', 't_pi']


@lru_cache(None)
def pst(lam):
    return ag_crank(lam), max(lam) - len(lam)


def feat(w):
    i = w.find('2')
    a = len(w) if i < 0 else i
    b = [] if i < 0 else [len(x) for x in w[i + 1:].split('2')]
    d = next((k for k in range(len(b) - 1) if b[k] > b[k + 1]), None)
    if d is None:
        return None
    tails = [x + 2 for x in b]
    pi = [1] * a + tails[:d + 1]
    c = tails[d + 1]
    lam = tuple(sorted(pi + [c], reverse=True))
    cr, rk = pst(lam)
    rest = tails[d + 2:]
    u = ''.join('2' + '1' * (x - 2) for x in rest)
    p = maj = 0
    for ch in u:
        if ch == '2':
            maj += p + 1
        p += int(ch)
    v = [cr, rk, c, tails[d], sum(pi), sum(map(int, u)), maj, u.count('2'), a, d + 1]
    return [x % 5 for x in v]


def work(args):
    n, pre = args
    out = [f for f in (feat(pre + r) for r in comps(n - sum(map(int, pre)))) if f is not None]
    return np.array(out, dtype=np.uint8).reshape(-1, len(COLS))


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    alive = None
    with Pool(procs) as pool:
        for n in (14, 19, 24, 29):
            X = np.concatenate(pool.map(work, [(n, p) for p in prefixes(n, min(10, n - 2))], chunksize=1))
            idx = np.ravel_multi_index(X.T.astype(np.int64), (5,) * len(COLS))
            H = np.bincount(idx, minlength=5 ** len(COLS)).reshape((5,) * len(COLS)).astype(complex)
            S = np.fft.ifftn(H) * H.size
            ok = np.abs(S) < 1e-6
            ok.flat[0] = False
            alive = ok if alive is None else alive & ok
            print('n =', n, '|E| =', len(X), 'nulle:', int(ok.sum()), 'vive:', int(alive.sum()), flush=True)
            if not alive.any():
                break
    for f in np.argwhere(alive)[:10]:
        print('VIVA', dict(zip(COLS, f.tolist())))
