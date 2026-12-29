# Punto 4, famiglia R' (crank GKS letto sulla parola, regolare): K(w) = sum_k h((mu_k - k) mod 5) + B(m mod 5), con
# mu_1, mu_2, ... le parti nell'ordine della parola rovesciata (code dall'ultima, poi gli 1), h = [4,1,0,1,4],
# B = [0,1,0,0,4] (ramo-B/sanity.py). Sulle ordinate K = kappa GKS. s = j K + sum_p c_p #p(w), p i 10 motivi di
# discesa fra code consecutive corte (come l29) e, in una seconda famiglia, i 10 motivi «a distanza» (una coda
# x <= 4 seguita piu' avanti da una coda y < x). FFT su (Z/5)^10, j = 1..4, n = 14, 19, 24, 29.
import sys
import numpy as np
sys.path.insert(0, '.')
from l26_feat import comps

H = [4, 1, 0, 1, 4]
BB = [0, 1, 0, 0, 4]
PAT = [(x, y) for x in range(1, 5) for y in range(x)]


def split(w):
    i = w.find('2')
    a = len(w) if i < 0 else i
    b = [] if i < 0 else [len(x) for x in w[i + 1:].split('2')]
    return a, b


def K(w):
    a, b = split(w)
    mu = [x + 2 for x in reversed(b)] + [1] * a
    return (sum(H[(m - k) % 5] for k, m in enumerate(mu, 1)) + BB[len(mu) % 5]) % 5


def feats(w, far):
    a, b = split(w)
    v = [0] * 10
    for i in range(len(b) - 1):
        for j in (range(i + 1, len(b)) if far else [i + 1]):
            if b[i] <= 4 and b[j] < b[i]:
                v[PAT.index((b[i], b[j]))] += 1
    return [x % 5 for x in v]


def ordered(w):
    a, b = split(w)
    return all(b[k] <= b[k + 1] for k in range(len(b) - 1))


if __name__ == '__main__':
    for n in (9, 14, 19, 24):
        O = [w for w in comps(n) if ordered(w)]
        print('controllo: K sulle ordinate di', n, np.bincount([K(w) for w in O], minlength=5), flush=True)
    for far in (False, True):
        alive = {j: None for j in range(1, 5)}
        for n in (14, 19, 24, 29):
            E = [w for w in comps(n) if not ordered(w)]
            X = np.array([feats(w, far) for w in E])
            k = np.array([K(w) for w in E])
            idx = np.ravel_multi_index(X.T, (5,) * 10)
            for j in range(1, 5):
                wt = np.exp(2j * np.pi * j * k / 5)
                Hh = np.bincount(idx, weights=wt.real, minlength=5 ** 10) + 1j * np.bincount(idx, weights=wt.imag, minlength=5 ** 10)
                S = np.fft.ifftn(Hh.reshape((5,) * 10)) * 5 ** 10
                ok = np.abs(S) < 1e-6
                alive[j] = ok if alive[j] is None else alive[j] & ok
            print('motivi', 'a distanza' if far else 'adiacenti', 'n =', n, '|E| =', len(E), 'vive per j:',
                  {j: int(alive[j].sum()) for j in alive}, flush=True)
