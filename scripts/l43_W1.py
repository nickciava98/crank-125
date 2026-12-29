# Punto 4, Problema W': G(o) = g(tipo del pre) + gamma(pi), gamma = f . I(pi), I = (crank, rank, omega, s, numero di
# parti, parte massima) mod 5, g tabella libera sui tipi (A; B, B; E1 a J = 2; E3, E3, E3; E1, E1 a J = 3; ai livelli
# J >= 4 g = indice del tipo). La condizione e' sum_tipi zeta^{g} T_tipo(f) = 0 con
# T_tipo(f) = sum_{pi} zeta^{f . I(pi)} sigma_tipo(omega, d): FFT su (Z/5)^6 per ogni tipo e ogni n, poi tutte le g
# (multinsiemi sui tipi uguali, g_A = 0). n = 14..39. Stampa le (f, g) vive.
import itertools
import sys
import numpy as np
sys.path.insert(0, '.')
from l39_conta_X import parts
from l26_feat import ag_crank

Z = np.exp(2j * np.pi / 5)
INF = 10 ** 9


def sigma(typ, om, d):
    if typ == 'A':
        S = [0] if d < 0 else {0: [0, 1, 4], 1: [0, 1, 2, 4]}.get(d, [0, 1, 2, 3, 4])
    elif typ == 'B':
        S = [i for i, c in ((4, d >= 0), (2, d >= 1), (3, d >= 2), (0, d >= 4), (1, om >= 2 and d >= 0)) if c]
    elif typ == 'E1':
        S = [i for i, c in ((0, d >= 4), (1, om >= 2 and d >= 0), (2, d >= 1)) if c]
    else:
        S = [0] if d >= 4 else []
    return sum(Z ** i for i in S) if S else 0


def T(typ, M):
    H = np.zeros((5,) * 6, dtype=complex)
    for pi in parts(M):
        om = pi.count(1)
        big = [x for x in pi if x >= 2]
        s = min(big) if big else 0
        d = s - 2 - om if big else INF
        sg = sigma(typ, om, d)
        if sg == 0:
            continue
        cr = ag_crank(list(pi)) if pi else 0
        rk = max(pi) - len(pi) if pi else 0
        I = tuple(x % 5 for x in (cr, rk, om, s, len(pi), max(pi) if pi else 0))
        H[I] += sg
    return np.fft.ifftn(H) * H.size  # T[f] = sum zeta^{f.I}


def multisets(r):
    return [np.array(c) for c in itertools.combinations_with_replacement(range(5), r)]


if __name__ == '__main__':
    B2, E3, E12 = multisets(2), multisets(3), multisets(3)[:0] or multisets(2)
    combos = [(b, e1, e3, e12) for b in B2 for e1 in range(5) for e3 in E3 for e12 in E12]
    wB = np.array([sum(Z ** x for x in b) for b, _, _, _ in combos])
    wE1 = np.array([Z ** e1 for _, e1, _, _ in combos])
    wE3 = np.array([sum(Z ** x for x in e3) for _, _, e3, _ in combos])
    wE12 = np.array([sum(Z ** x for x in e12) for _, _, _, e12 in combos])
    F, C = None, None  # coppie vive (indice di f, indice della g), in forma sparsa
    for n in (14, 19, 24, 29, 34, 39):
        k = (n - 4) // 5
        TA = T('A', 5 * k).ravel()
        TB = T('B', 5 * (k - 1)).ravel(); TE1 = T('E1', 5 * (k - 1)).ravel()
        TE3 = T('E3', 5 * (k - 2)).ravel() if k >= 2 else np.zeros_like(TA)
        TE12 = T('E1', 5 * (k - 2)).ravel() if k >= 2 else np.zeros_like(TA)
        if F is None:
            FF, CC = [], []
            for f0 in range(0, TA.size, 500):
                sl = slice(f0, f0 + 500)
                tot = TA[sl, None] + TB[sl, None] * wB[None] + TE1[sl, None] * wE1[None] + \
                    TE3[sl, None] * wE3[None] + TE12[sl, None] * wE12[None]
                a, b = np.nonzero(np.abs(tot) < 1e-6)
                FF.append(a + f0); CC.append(b)
            F, C = np.concatenate(FF), np.concatenate(CC)
        else:
            tot = TA[F] + TB[F] * wB[C] + TE1[F] * wE1[C] + TE3[F] * wE3[C] + TE12[F] * wE12[C]
            keep = np.abs(tot) < 1e-6
            F, C = F[keep], C[keep]
        print('n =', n, 'vive (f, g):', len(F), flush=True)
        if len(F) == 0:
            break
    for fi, ci in list(zip(F, C))[:10]:
        print(np.unravel_index(fi, (5,) * 6), combos[ci])
