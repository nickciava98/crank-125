# Giro certezza (09/12/2026), punto 3: controlli numerici dell'ostruzione per le statistiche lineari di raggio finito.
# s_g(w) = somma di g sulle finestre di lunghezza l di #^(l-1) w #^(l-1), g tabella a valori in Z/5.
# (a) costanti: Re Li2(zeta) = pi^2/150, Cl2(2pi/5) > 0, relazione di distribuzione;
# (b) asintotica radiale di Pi(v; xi e^-t) = prod (1 - v (xi e^-t)^m)^-1 contro la formula di Mellin;
# (c) per tabelle casuali: alpha, beta della tabella; somme sulle ordinate O_N(j) (N = 5k+4) e crescita;
#     classi di s_g su E_N = W_N meno ordinate (non uguali).
# Uso: c04_raggio.py [seme] [numero di tabelle]
import sys
import cmath
import math
import random
from itertools import product
import numpy as np

Z = cmath.exp(2j * math.pi / 5)


def li2(z, K=200000):
    return sum(z ** k / k ** 2 for k in range(1, K))


def costanti():
    L = li2(Z)
    print('(a) Li2(zeta) =', L, ' pi^2/150 =', math.pi ** 2 / 150, ' Cl2(2pi/5) = Im =', L.imag)
    for x in (0.3, 0.7 + 0.2j):
        lhs = sum(li2(x * Z ** r, 20000) for r in range(5))
        print('    distribuzione: sum_r Li2(x z^r) =', lhs, ' Li2(x^5)/5 =', li2(x ** 5, 20000) / 5)


def logPi(v, xi, t, M=None):
    M = M or int(60 / t)
    s = 0
    for m in range(1, M):
        s -= cmath.log(1 - v * (xi * math.exp(-t)) ** m)
    return s


def asintotica():
    print('(b) log Pi(v; e^-t) - Li2(v)/t - log(1-v)/2  (atteso O(t))')
    for v in (Z, Z ** 2):
        L = li2(v)
        for t in (0.05, 0.02, 0.01):
            d = logPi(v, 1, t) - L / t - 0.5 * cmath.log(1 - v)
            print('    v = zeta^%d t = %.3f  differenza %s' % (round(cmath.phase(v) / (2 * math.pi / 5)), t, d))
    print('    log|Pi(v; xi e^-t)| - pi^2/(150t) per xi primitiva (atteso c log(1/t) + O(1))')
    for v in (Z, 1):
        for t in (0.04, 0.02, 0.01, 0.005):
            d = logPi(v, Z, t).real - math.pi ** 2 / (150 * t)
            print('    v = %s t = %.3f  %.4f' % ('zeta' if v == Z else '1', t, d))


SYM = '12#'


def tabella(l, rng):
    return {w: rng.randrange(5) for w in map(''.join, product(SYM, repeat=l))}


def ab(g, l):
    """alpha = g(1^l); beta = beta' - 2 alpha con beta' = g(21^(l-1)) + sum_i g(1^i 2 1^(l-1-i)) - (l-1) g(1^l)"""
    al = g['1' * l]
    bp = g['2' + '1' * (l - 1)] + sum(g['1' * i + '2' + '1' * (l - 1 - i)] for i in range(1, l)) - (l - 1) * al
    return al % 5, (bp - 2 * al) % 5


class Stat:
    def __init__(self, g, l):
        self.g, self.l = g, l
        self.states = [''.join(x) for x in product(SYM, repeat=l - 1)]
        self.idx = {s: i for i, s in enumerate(self.states)}
        self.start = self.idx['#' * (l - 1)]

    def step(self, st, word):
        s, w = self.states[st], 0
        for ch in word:
            win = s + ch
            w += self.g[win]
            s = win[1:]
        return self.idx[s], w % 5

    def fine(self, st):
        return self.step(st, '#' * (self.l - 1))[1]

    def trans(self, word):
        S = len(self.states)
        dst = np.zeros(S, dtype=np.int64)
        wt = np.zeros(S, dtype=np.int64)
        for st in range(S):
            dst[st], wt[st] = self.step(st, word)
        return dst, wt


def applica(vec, dst, wt):
    """vec: (S, 5) conteggi per stato e peso; restituisce il vettore dopo la transizione"""
    out = np.zeros_like(vec)
    S = vec.shape[0]
    for st in range(S):
        out[dst[st]] += np.roll(vec[st], wt[st])
    return out


def ordinate(stat, N):
    S = len(stat.states)
    f = np.zeros((N + 1, S, 5), dtype=np.int64)
    f[0, stat.start, 0] = 1
    for p in range(1, N + 1):
        word = '1' if p == 1 else '2' + '1' * (p - 2)
        dst, wt = stat.trans(word)
        for n in range(p, N + 1):
            f[n] += applica(f[n - p], dst, wt)
    return f


def tutte(stat, N):
    S = len(stat.states)
    f = np.zeros((N + 1, S, 5), dtype=np.int64)
    f[0, stat.start, 0] = 1
    T1, T2 = stat.trans('1'), stat.trans('2')
    for n in range(1, N + 1):
        f[n] = applica(f[n - 1], *T1)
        if n >= 2:
            f[n] += applica(f[n - 2], *T2)
    return f


def classi(stat, f, n):
    c = np.zeros(5, dtype=np.int64)
    for st in range(len(stat.states)):
        c += np.roll(f[n, st], stat.fine(st))
    return c


def somma(c, j):
    return sum(int(c[r]) * Z ** (j * r) for r in range(5))


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    T = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    costanti()
    asintotica()
    rng = random.Random(seed)
    NMAX = 204
    print('(c) tabelle casuali, seme', seed)
    nuguali = 0
    for it in range(T):
        l = rng.choice([1, 2, 3])
        g = tabella(l, rng)
        st = Stat(g, l)
        al, be = ab(g, l)
        fo, fw = ordinate(st, NMAX), tutte(st, 34)
        eq = []
        for n in (9, 14, 19, 24, 29, 34):
            cE = classi(st, fw, n) - classi(st, fo, n)
            eq.append(len(set(cE.tolist())) == 1)
        nuguali += sum(eq)
        j = 1 if be == 0 else pow(be, -1, 5)
        cres = []
        for N in (54, 104, 154, 204):
            O = abs(somma(classi(st, fo, N), j))
            att = math.exp(2 * math.pi * math.sqrt(N / (6 if be == 0 else 150)))
            cres.append('%d:%.3g(%.3g)' % (N, O, O / att))
        if it < 25 or not all(not e for e in eq):
            print('  l=%d alpha=%d beta=%d j=%d  E uguali per n=9..34: %s  |O_N(j)| (rapporto con exp(2pi sqrt(N/c))): %s'
                  % (l, al, be, j, ''.join('S' if e else '-' for e in eq), ' '.join(cres)), flush=True)
    print('tabelle', T, 'casi (tabella, n) con classi uguali su E_n:', nuguali)
