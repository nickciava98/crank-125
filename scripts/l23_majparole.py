# Punto 4, famiglia M2: s(w) = c . maj(w) + f . I(Psi(w)) mod 5 su E_n, con maj(w) la somma delle prime celle dei
# domino di w (equidistribuita mod 5 su W_{5k+4}, verificato) e I invarianti della partizione Psi(w).
# Per w = 1^a 2 1^{b_1} ... 2 1^{b_t} con code c_i = b_i + 2: maj = t(a + 1) + sum_i (t - i) c_i.
# Sulla fibra di lambda la distribuzione di sum_i (t - i) c_i mod 5 sulle disposizioni distinte delle code dipende
# solo dai residui c_i mod 5: si conta per programmazione dinamica sui residui, per il fattore costante
# prod_r (m_r! / prod_{v = r} m_v!) delle disposizioni dentro ogni classe di residuo.
# Uso: l23_majparole.py n1 n2 ...
import sys
from functools import lru_cache
from math import factorial

import numpy as np

sys.path.insert(0, '../ramo-B')
from fam import parts  # noqa: E402
from l21_mahon import invariants  # noqa: E402

Z = np.exp(2j * np.pi / 5)


@lru_cache(None)
def arr(cnt, pos_mod):
    # cnt = numero di code rimaste per residuo; si piazza la coda alla posizione con peso (t - i) = pos_mod
    if not any(cnt):
        return (1, 0, 0, 0, 0)
    out = [0] * 5
    for r in range(5):
        if cnt[r]:
            c2 = list(cnt); c2[r] -= 1
            sub = arr(tuple(c2), (pos_mod - 1) % 5)
            sh = (r * pos_mod) % 5
            for i in range(5):
                out[(i + sh) % 5] += sub[i]
    return tuple(out)


def dist(lam):
    a = lam.count(1)
    tails = sorted(x for x in lam if x >= 2)
    t = len(tails)
    cnt = [0] * 5
    for x in tails:
        cnt[x % 5] += 1
    mult = 1
    for r in range(5):
        vals = [x for x in tails if x % 5 == r]
        m = factorial(len(vals))
        for v in set(vals):
            m //= factorial(vals.count(v))
        mult *= m
    # la prima coda ha peso t - 1
    d = arr(tuple(cnt), (t - 1) % 5)
    shift = (t * (a + 1)) % 5
    D = [0] * 5
    for i in range(5):
        D[(i + shift) % 5] += d[i] * mult
    # togli la parola ordinata
    o = (t * (a + 1) + sum((t - 1 - i) * c for i, c in enumerate(tails))) % 5
    D[o] -= 1
    return D


def run(ns, keys, c=1):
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
            # c . maj: la distribuzione di maj e' d, quella di c maj si ottiene con zeta^c
            H[idx] += sum(d[i] * Z ** (c * i % 5) for i in range(5))
        S = np.fft.ifftn(H) * 5 ** k
        ok = np.abs(S) < 1e-6 * max(1, size)
        alive = ok if alive is None else alive & ok
        print('c =', c, 'n =', n, '|E| =', size, 'nulle:', int(ok.sum()), 'vive:', int(alive.sum()), flush=True)
    return alive


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1:]] or [9, 14, 19, 24, 29]
    keys = ['a', 't', 'L', 'rank', 'crankAG', 'dist', 'distT', 'minT', 'm2']
    for c in (1, 2):
        alive = run(ns, keys, c)
        for f in np.argwhere(alive)[:10]:
            print(dict(zip(keys, f.tolist())))
