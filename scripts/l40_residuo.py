# Punto 4: il residuo Y_n di X_n ai livelli J <= 3 (per J >= 4 i 5 tipi di pre hanno lo stesso insieme mancante e
# l'indice del tipo e' gia' un crank). Elementi (J, pre, pi, fill) con fill fuori da S; t = f . I con
# I = (fill, crank, rank, omega, parte minima >= 2, classe di d, J, indice del pre, [c >= 2], numero di parti) mod 5.
# FFT su (Z/5)^10, n = 9..44. Stampa |Y_n| e le f vive.
import sys
import numpy as np
sys.path.insert(0, '.')
from l38_classi_S import predicted, INF
from l39_conta_X import parts, phi, pres
from l26_feat import ag_crank


def feats(n):
    k = (n - 4) // 5
    rows = []
    for J in (1, 2, 3):
        if J > k + 1:
            continue
        P = [''] if J == 1 else pres(J - 1)
        for ti, pre in enumerate(P):
            for pi in parts(5 * (k - J + 1)):
                S = predicted(pre, phi(pi))
                if not S:
                    continue
                om = pi.count(1)
                big = [x for x in pi if x >= 2]
                s = min(big) if big else 0
                d = (s - 2 - om) if big else INF
                dc = 0 if d < 0 else (min(d, 4) + 1)
                cr = ag_crank(list(pi)) if pi else 0
                rk = (max(pi) - len(pi)) if pi else 0
                for f in range(5):
                    if f not in S:
                        rows.append([f, cr, rk, om, s, dc, J, ti, int(om >= 2), len(pi)])
    return np.array(rows) % 5


if __name__ == '__main__':
    alive = None
    for n in (9, 14, 19, 24, 29, 34, 39, 44):
        X = feats(n)
        idx = np.ravel_multi_index(X.T, (5,) * 10)
        H = np.bincount(idx, minlength=5 ** 10).reshape((5,) * 10).astype(complex)
        S = np.fft.fftn(H)
        ok = np.abs(S) < 1e-6
        ok.flat[0] = False
        alive = ok if alive is None else alive & ok
        print('n =', n, '|Y_n| =', len(X), 'vive:', int(alive.sum()), flush=True)
        if not alive.any():
            break
    if alive.any():
        for f in np.argwhere(alive)[:20]:
            print(f.tolist())
