# Punto 4, Corollario X2: p(5k+4) = sum_J sum_{pre} sum_{pi |- 5(k-J+1)} |S(pre, pi)|, con |S| che dipende solo da
# (tipo del pre, omega = numero di 1 di pi, s = parte minima >= 2 di pi). Conteggio per programmazione dinamica:
# N(M, s) = partizioni di M con parti >= s; partizioni di 5m con omega uni e parte minima >= 2 uguale a s:
# N(5m - omega - s, s). Controllo contro p(5k+4) (ricorrenza pentagonale di Eulero), k <= 40, e il residuo mod 5.
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
INF = 10 ** 9


@lru_cache(None)
def N(M, s):
    if M == 0:
        return 1
    if M < s:
        return 0
    return N(M - s, s) + N(M, s + 1)


def p(n):
    P = [1] + [0] * n
    for m in range(1, n + 1):
        t, k = 0, 1
        while True:
            g1 = k * (3 * k - 1) // 2
            if g1 > m:
                break
            sg = 1 if k % 2 else -1
            t += sg * P[m - g1]
            g2 = k * (3 * k + 1) // 2
            if g2 <= m:
                t += sg * P[m - g2]
            k += 1
        P[m] = t
    return P[n]


def S_size(typ, c, d):
    if typ == 'A':
        return 1 if d < 0 else {0: 3, 1: 4}.get(d, 5)
    if typ == 'B':  # e = -inf o 0
        return (d >= 4) + (c >= 2 and d >= 0) + (d >= 1) + (d >= 2) + (d >= 0)
    if typ == 'E1':
        return (d >= 4) + (c >= 2 and d >= 0) + (d >= 1)
    return int(d >= 4)  # E3


def classes(M):
    # (c, d, numero) per le partizioni di M
    out = []
    for om in range(M + 1):
        R = M - om
        if R == 0:
            out.append((om, INF, 1))
            continue
        for s in range(2, R + 1):
            v = N(R - s, s)
            if v:
                out.append((om, s - 2 - om, v))
    return out


def types(J):
    if J == 1:
        return ['A']
    if J == 2:
        return ['B', 'B', 'E1']
    if J == 3:
        return ['E3'] * 3 + ['E1'] * 2
    return ['E3'] * 5


if __name__ == '__main__':
    ok = True
    for k in range(0, 41):
        tot = 0; res = 0
        for J in range(1, k + 2):
            cl = classes(5 * (k - J + 1))
            for t in types(J):
                for c, d, v in cl:
                    tot += v * S_size(t, c, d)
                    if J <= 3:
                        res += v * S_size(t, c, d)
        good = tot == p(5 * k + 4)
        ok &= good
        if k <= 8 or k % 10 == 0:
            print('k =', k, 'somma =', tot, 'p(5k+4) =', p(5 * k + 4), good, 'parte J <= 3 mod 5 =', res % 5)
    print('identita per k <= 40:', ok)
