# Giro certezza (09/12/2026), punto 3: controlli del Teorema RF (statistiche lineari di raggio finito).
# s_g(w) = somma di g sulle finestre di lunghezza l di #^(l-1) w #^(l-1), g a valori in Z/5.
# (1) Lemma S (forma sulle ordinate): s_g(Phi(lam)) = phi(lam_S, eps) + delta*eps + sum_{parti m >= T} (alpha m + beta),
#     T = l + 2, eps = [lam ha una parte >= T]; controllo su ogni partizione di n <= 22, tabelle casuali.
# (2) Corollario: d(q) = R1(q) + R2(q) Pi_T(v; xi q), coefficienti esatti in Z[zeta] fino a q^60.
# (3) Lemma M: log Pi_T(v; psi e^-t) = C/t + b log t + c + O(t) con C, b previsti; differenze a t, t/2, t/4.
# Uso: c05_raggio.py [seme] [tabelle]
import sys
import cmath
import math
import random
from itertools import product

Z = cmath.exp(2j * math.pi / 5)
SYM = '12#'


def parts(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def phi_word(lam):
    return '1' * lam.count(1) + ''.join('2' + '1' * (j - 2) for j in sorted(x for x in lam if x >= 2))


def s_direct(g, l, w):
    p = '#' * (l - 1) + w + '#' * (l - 1)
    return sum(g[p[i:i + l]] for i in range(len(p) - l + 1)) % 5


def ab(g, l):
    al = g['1' * l]
    be = g['2' + '1' * (l - 1)] - (l + 1) * al + sum(g['1' * i + '2' + '1' * (l - 1 - i)] for i in range(1, l))
    de = sum(g['1' * i + '#' * (l - i)] - g['1' * i + '2' + '1' * (l - 1 - i)] for i in range(1, l))
    return al % 5, be % 5, de % 5


def phi_left(g, l, small_word, eps):
    """finestre che cominciano nel bordo sinistro o in y_S, con dopo y_S il prefisso 2 1^(l-2) (eps=1) o # (eps=0)"""
    suf = ('2' + '1' * (l - 2))[:l - 1] if eps else '#' * (l - 1)
    p = '#' * (l - 1) + small_word + suf
    return sum(g[p[i:i + l]] for i in range(len(small_word) + l - 1)) % 5


def check_lemma_S(rng, ntab, NMAX=22):
    bad = tot = 0
    for _ in range(ntab):
        l = rng.choice([1, 2, 3, 4])
        g = {w: rng.randrange(5) for w in map(''.join, product(SYM, repeat=l))}
        T = l + 2
        al, be, de = ab(g, l)
        for n in range(1, NMAX + 1):
            for lam in parts(n):
                small = tuple(x for x in lam if x < T)
                big = [x for x in lam if x >= T]
                eps = 1 if big else 0
                f = phi_left(g, l, phi_word(small), eps) + de * eps + sum(al * m + be for m in big)
                tot += 1
                bad += (f - s_direct(g, l, phi_word(lam))) % 5 != 0
    print('(1) Lemma S: partizioni controllate', tot, 'discordanze', bad)


# polinomi in Z[zeta] come vettori di 5 interi (coefficienti di zeta^0..4), serie troncate a NQ
NQ = 60


def zpow(e):
    v = [0] * 5
    v[e % 5] = 1
    return v


def smul(a, b):
    out = [[0] * 5 for _ in range(NQ + 1)]
    for i, x in enumerate(a):
        if not any(x):
            continue
        for j in range(NQ + 1 - i):
            y = b[j]
            if not any(y):
                continue
            o = out[i + j]
            for r in range(5):
                if x[r]:
                    for u in range(5):
                        if y[u]:
                            o[(r + u) % 5] += x[r] * y[u]
    return out


def sadd(a, b, sb=1):
    return [[x + sb * y for x, y in zip(u, w)] for u, w in zip(a, b)]


def check_gf(rng, ntab):
    bad = 0
    for _ in range(ntab):
        l = rng.choice([1, 2, 3])
        g = {w: rng.randrange(5) for w in map(''.join, product(SYM, repeat=l))}
        T = l + 2
        al, be, de = ab(g, l)
        d = [[0] * 5 for _ in range(NQ + 1)]
        A = [[[0] * 5 for _ in range(NQ + 1)] for _ in range(2)]
        for n in range(NQ + 1):
            for lam in parts(n) if n <= 40 else ():
                d[n][s_direct(g, l, phi_word(lam))] += 1
            for lam in parts(n, T - 1):
                w = phi_word(lam)
                for eps in (0, 1):
                    A[eps][n][phi_left(g, l, w, eps)] += 1
        # Pi_T(v; xi q) = prod_{m>=T} 1/(1 - zeta^(be + al m) q^m)
        Pi = [[0] * 5 for _ in range(NQ + 1)]
        Pi[0] = zpow(0)
        for m in range(T, NQ + 1):
            geo = [[0] * 5 for _ in range(NQ + 1)]
            for c in range(0, NQ // m + 1):
                geo[c * m] = zpow(c * (be + al * m))
            Pi = smul(Pi, geo)
        R2 = [[x[(r - de) % 5] for r in range(5)] for x in A[1]]
        R1 = sadd(A[0], R2, -1)
        one = [[0] * 5 for _ in range(NQ + 1)]
        one[0] = zpow(0)
        rhs = sadd(R1, smul(R2, Pi))
        for n in range(41):
            a, b = d[n], rhs[n]
            diff = [a[r] - b[r] for r in range(5)]
            bad += len(set(diff)) != 1  # uguali in Z[zeta]: differenza multipla di (1,1,1,1,1)
    print('(2) d = R1 + R2 Pi_T: tabelle', ntab, 'coefficienti n <= 40 discordanti', bad)


def li2(z, K=400000):
    return sum(z ** k / k ** 2 for k in range(1, K))


def logPi(v, psi, t, T):
    s = 0
    M = int(80 / t)
    x = psi * math.exp(-t)
    xm = x ** T
    for m in range(T, M):
        s -= cmath.log(1 - v * xm)
        xm *= x
    return s


def check_M():
    print('(3) Lemma M: resto log Pi_T - C/t - b log t, a t = 0.02, 0.01, 0.005 (atteso: converge, salti ~ O(t))')
    for T in (3, 5):
        for e in range(5):
            v = Z ** e
            for h in range(5):
                psi = Z ** h
                if h == 0:
                    if e == 0:
                        C, b = math.pi ** 2 / 6, 0.5  # Pi_1 ha (1/2) log t; il fattore prod_{m<T}(1-q^m) aggiunge (T-1) log t
                        b = 0.5 + (T - 1)
                    else:
                        C, b = li2(v), 0.0
                else:
                    C = math.pi ** 2 / 150
                    rho = next(r for r in range(5) if abs(v * psi ** r - 1) < 1e-9)
                    m0 = next(m for m in range(T, T + 5) if m % 5 == rho)
                    b = m0 / 5 - 0.5
                if h > 2:
                    continue
                res = [logPi(v, psi, t, T) - C / t - b * math.log(t) for t in (0.02, 0.01, 0.005)]
                print('    T=%d v=zeta^%d psi=zeta^%d  C=%.6f b=%.2f  resti %s' % (
                    T, e, h, C.real if isinstance(C, complex) else C, b,
                    ' '.join('%.5f%+.5fi' % (r.real, r.imag) for r in res)), flush=True)


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    nt = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    rng = random.Random(seed)
    check_lemma_S(rng, nt)
    check_gf(rng, 4)
    check_M()
