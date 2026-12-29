# Riga 24 (20/12/2026): sigma_25 esattamente come nella Definizione dell'articolo, riscritta da zero (senza clib).
# Abaco con 5r perle, n_i = perle sul filo i - r, |c| = (5/2)|n|^2 + sum i n_i, crank = 4n0+n1+n3+4n4 mod 5,
# gamma(c) = theta_i^{-1}(c) con i = 2 crank(c) mod 5 (inversa calcolata risolvendo il sistema lineare in Q).
# Controlli: (1) taglia del nucleo dal vettore = |lambda| - 5|Q|; (2) theta_i(gamma c) = c e gamma c intero;
# (3) 25 classi uguali a n = 24, 49, 74; (4) indice: theta_i(H) = coset T_i su una scatola di vettori.
import sys
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from multiprocessing import Pool


def theta(i, m):
    m0, m1, m2, m3, m4 = m
    return [
        [m1+2*m2+2*m4+1, -m1-m2+m3+m4+1, 2*m1+m2+2*m3, -2*m2-2*m3-m4-1, -2*m1-m3-2*m4-1],
        [2*m1+m3+2*m4+1, -m2-2*m3-2*m4-1, -2*m1-2*m2-m4, m1+2*m2+2*m3, -m1+m2-m3+m4],
        [m1-m2+m3-m4, 2*m2+2*m3+m4+1, -m1-2*m3-2*m4-1, -2*m1-2*m2-m3, 2*m1+m2+2*m4],
        [-2*m1-m2-2*m4, -m1-2*m2-2*m3, 2*m2+m3+2*m4+1, m1+m2-m3-m4-1, 2*m1+2*m3+m4],
        [-2*m1-2*m3-m4, 2*m1+2*m2+m3, m1-m2-m3+m4, m2+2*m3+2*m4+1, -m1-2*m2-2*m4-1]][i]


def unit(k):
    v = [0] * 5
    if k:
        v[k] = 1
        v[0] = -1
    return v


INV = []
for i in range(5):
    c0 = theta(i, [0] * 5)
    A = [[Fr(theta(i, unit(k))[r] - c0[r]) for k in range(1, 5)] for r in range(1, 5)]
    # inverse of the 4x4 matrix by Gauss-Jordan
    M = [row + [Fr(int(r == c)) for c in range(4)] for r, row in enumerate(A)]
    for col in range(4):
        p = next(r for r in range(col, 4) if M[r][col] != 0)
        M[col], M[p] = M[p], M[col]
        M[col] = [x / M[col][col] for x in M[col]]
        for r in range(4):
            if r != col:
                M[r] = [x - M[r][col] * y for x, y in zip(M[r], M[col])]
    INV.append(([row[4:] for row in M], c0))


def theta_inv(i, n):
    B, c0 = INV[i]
    d = [Fr(n[r] - c0[r]) for r in range(1, 5)]
    m = [sum(B[r][k] * d[k] for k in range(4)) for r in range(4)]
    assert all(x.denominator == 1 for x in m), (i, n, m)
    m = [int(x) for x in m]
    m = [-sum(m)] + m
    assert theta(i, m) == list(n)
    return m


def size(n):
    s2 = 5 * sum(x * x for x in n) + 2 * sum(i * x for i, x in enumerate(n))
    assert s2 % 2 == 0
    return s2 // 2


def crank(n):
    return (4 * n[0] + n[1] + n[3] + 4 * n[4]) % 5


def gamma(c):
    return theta_inv((2 * crank(c)) % 5, c)


def core_quot(lam):
    L = len(lam)
    N = L + (-L) % 5
    beads = [(lam[j] if j < L else 0) + (N - 1 - j) for j in range(N)]
    runs = [sorted(b // 5 for b in beads if b % 5 == r) for r in range(5)]
    n = [len(x) - N // 5 for x in runs]
    Q = [sum(p - j for j, p in enumerate(x)) for x in runs]  # |Q_r| = sum of gaps below the beads
    return n, Q


def sigma25(lam):
    n, Q = core_quot(lam)
    S = sum(Q)
    assert size(n) == sum(lam) - 5 * S
    if S % 5:
        e2 = sum(i * q for i, q in enumerate(Q)) % 5
    else:
        e2 = crank(gamma(n))
    return 5 * crank(n) + e2


def parts(n, m):
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def job(args):
    n, first = args
    return Counter(sigma25((first,) + r) for r in parts(n - first, first))


def index_check(R=4):
    bad = 0
    for i in range(5):
        img = set()
        for v in product(range(-R, R + 1), repeat=4):
            img.add(tuple(theta(i, [-sum(v)] + list(v))))
        for v in product(range(-R, R + 1), repeat=4):
            nn = [-sum(v)] + list(v)
            inT = (nn[1] + 2*nn[2] + 3*nn[3] + 4*nn[4]) % 5 == 4 and crank(nn) == (3 * i) % 5
            if inT:
                theta_inv(i, nn)  # asserts integrality and theta(theta_inv) = n
            if (tuple(nn) in img) and not inT:
                bad += 1
    return bad


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    print('index check (theta_i(H) within T_i, T_i covered):', 'bad =', index_check())
    with Pool(procs) as pool:
        for n in (24, 49, 74):
            tot = Counter()
            for c in pool.imap_unordered(job, [(n, f) for f in range(1, n + 1)]):
                tot.update(c)
            vals = sorted(set(tot.values()))
            print(n, 'partizioni', sum(tot.values()), 'classi', len(tot), 'valori', vals, flush=True)
