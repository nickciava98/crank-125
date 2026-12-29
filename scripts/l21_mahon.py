# Punto 4, famiglia M: s(w) = inv(b) + f . I(lambda) mod 5 su E_n, dove w = 1^a 2 1^{b_1} ... 2 1^{b_t},
# lambda = Psi(w) la partizione delle parti (a uni, code b_i + 2), inv(b) le inversioni della successione delle code
# (equidistribuita con maj, MacMahon) e I un vettore di invarianti di lambda. Sulla fibra di lambda in E_n la
# distribuzione di inv mod 5 e' [t; m_2, m_3, ...]_q - 1 ridotto mod q^5 - 1 (si toglie la parola ordinata, inv = 0).
# Per ogni n si fa la FFT su (Z/5)^k di sum_lambda zeta^{f.I} D_lambda(zeta) e si tengono le f con somma nulla.
# Uso: l21_mahon.py n1 n2 ...
import sys
from functools import lru_cache

import numpy as np

sys.path.insert(0, '../ramo-B')
from fam import parts  # noqa: E402

Z = np.exp(2j * np.pi / 5)


@lru_cache(None)
def qbin(N, k):
    if k < 0 or k > N:
        return (0,) * 5
    if k == 0 or k == N:
        return (1, 0, 0, 0, 0)
    a = qbin(N - 1, k - 1)
    b = qbin(N - 1, k)
    # [N,k] = [N-1,k-1] + q^k [N-1,k]
    return tuple(a[i] + b[(i - k) % 5] for i in range(5))


def mul(u, v):
    w = [0] * 5
    for i in range(5):
        if u[i]:
            for j in range(5):
                w[(i + j) % 5] += u[i] * v[j]
    return w


def qmult(ms):
    tot = 0
    r = [1, 0, 0, 0, 0]
    for m in ms:
        tot += m
        r = mul(r, qbin(tot, m))
    return r


def ag_crank(lam):
    w = lam.count(1)
    if w == 0:
        return max(lam) if lam else 0
    return sum(1 for x in lam if x > w) - w


def invariants(lam):
    a = lam.count(1)
    tails = [x for x in lam if x >= 2]
    t = len(tails)
    L = max(lam)
    return {
        'a': a, 't': t, 'L': L, 'rank': L - len(lam), 'crankAG': ag_crank(lam), 'dist': len(set(lam)),
        'distT': len(set(tails)), 'minT': min(tails) if tails else 0, 'm2': lam.count(2),
        'sumT2': sum(x * x for x in tails),
    }


def dist(lam):
    tails = [x for x in lam if x >= 2]
    ms = [tails.count(v) for v in sorted(set(tails))]
    d = qmult(ms)
    d[0] -= 1
    return d


def run(ns, keys):
    k = len(keys)
    alive = None
    for n in ns:
        H = np.zeros((5,) * k, dtype=complex)
        size = 0
        for lam in parts(n):
            d = dist(lam)
            size += sum(d)
            if not any(d):
                continue
            I = invariants(lam)
            idx = tuple(I[x] % 5 for x in keys)
            H[idx] += sum(d[i] * Z ** i for i in range(5))
        S = np.fft.ifftn(H) * 5 ** k  # S[f] = sum_I H[I] zeta^{f.I}
        ok = np.abs(S) < 1e-6 * max(1, size)
        alive = ok if alive is None else alive & ok
        print('n =', n, '|E| =', size, 'f con somma nulla:', int(ok.sum()), 'vive:', int(alive.sum()), flush=True)
    return alive


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1:]] or [9, 14, 19, 24, 29]
    keys = ['a', 't', 'L', 'rank', 'crankAG', 'dist', 'distT', 'minT', 'm2']
    alive = run(ns, keys)
    for f in np.argwhere(alive)[:20]:
        print(dict(zip(keys, f.tolist())))
