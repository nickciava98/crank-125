# Punto 4, famiglia O-lineare: come l36, con g(o) = f . I(y_o) mod 5, I = 10 invarianti dell'ordinata canonica y_o
# (etichetta minima o massima): K, crank, rank, kappa, a, t, parte massima, J (livello della finestra), numero di
# ordinate nell'orbita, numero di parti distinte. La condizione e' sum_o zeta^{f . I(o)} sigma(S_o) = 0, con
# sigma(S) = sum_{i in S} zeta^i sulle etichette ordinate dell'orbita: FFT su (Z/5)^10, n = 9..29.
import sys
import numpy as np
sys.path.insert(0, '.')
from l35_orbite import Wd, comps, ordered, rstats
from l33_krev import split

Z = np.exp(2j * np.pi / 5)

if __name__ == '__main__':
    alive = {}
    for n in (9, 14, 19, 24, 29):
        seen = set()
        rows = {'min': [], 'max': []}
        wts = []
        for w in comps(n):
            if not ordered(w):
                continue
            orb = [Wd.act(w, i) for i in range(5)]
            key = min(orb)
            if key in seen:
                continue
            seen.add(key)
            Y = sorted((Wd.idx[Wd.split(x)[1]], x) for x in orb if ordered(x))
            if len(Y) == 5:
                continue
            wts.append(sum(Z ** f for f, _ in Y))
            pre = Wd.split(w)[0]
            J = sum(map(int, pre)) // 5 + 1
            for can, y in (('min', Y[0]), ('max', Y[-1])):
                a, b = split(y[1])
                lam = [1] * a + [x + 2 for x in b]
                rows[can].append(rstats(y[1]) + [a, len(b), max(lam), J, len(Y), len(set(lam))])
        wts = np.array(wts)
        for can in ('min', 'max'):
            X = np.array(rows[can]) % 5
            idx = np.ravel_multi_index(X.T, (5,) * 10)
            H = np.bincount(idx, weights=wts.real, minlength=5 ** 10) + 1j * np.bincount(idx, weights=wts.imag, minlength=5 ** 10)
            S = np.fft.ifftn(H.reshape((5,) * 10)) * 5 ** 10
            ok = np.abs(S) < 1e-6
            alive[can] = ok if can not in alive else alive[can] & ok
        print('n =', n, 'orbite non piene:', len(wts), {c: int(v.sum()) for c, v in alive.items()}, flush=True)
    for c, v in alive.items():
        print(c, [f.tolist() for f in np.argwhere(v)[:10]])
