# Libreria autonoma del round (08/12/2026): abaco, GKS beta/kappa, Lemma 1 (theta), Phi.
# Ricopia senza exec le definizioni di codice/gks_action.py, ramo-A/a6_gamma.py, a7_iota.py, codice/gm.py.
from fractions import Fraction as Fr
import sys
sys.setrecursionlimit(100000)


def parts(n, m=None):
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def abacus(lam):
    m = len(lam)
    m += (-m) % 5
    if m == 0:
        m = 5
    L = list(lam) + [0] * (m - len(lam))
    beta_ = [L[i] + (m - 1 - i) for i in range(m)]
    run = [sorted([b // 5 for b in beta_ if b % 5 == r], reverse=True) for r in range(5)]
    c = [len(x) - m // 5 for x in run]
    quo = [tuple(x for x in (lv - (len(run[r]) - 1 - j) for j, lv in enumerate(run[r])) if x > 0) for r in range(5)]
    return c, quo


def unabacus(c, quo):
    base = max(0, -min(c)) + max(len(q) for q in quo) + 1
    beta_ = []
    for r in range(5):
        k = base + c[r]
        q = list(quo[r]) + [0] * (k - len(quo[r]))
        beta_ += [5 * (q[j] + (k - 1 - j)) + r for j in range(k)]
    beta_.sort(reverse=True)
    m = len(beta_)
    return tuple(x for x in (beta_[i] - (m - 1 - i) for i in range(m)) if x > 0)


def csize(c):
    return Fr(5, 2) * sum(x * x for x in c) + sum(i * x for i, x in enumerate(c))


V = [(1, -1, 0, 0, 0), (0, 1, -1, 0, 0), (0, 0, 1, -1, 0), (0, 0, 0, 1, -1), (1, 1, 0, -1, -1)]


def solve(A, b):
    n = len(A[0])
    M = [[Fr(x) for x in row] + [Fr(y)] for row, y in zip(A, b)]
    piv = []
    r = 0
    for col in range(n):
        p = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][col] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                M[i] = [x - M[i][col] * y for x, y in zip(M[i], M[r])]
        piv.append(col)
        r += 1
    assert all(all(x == 0 for x in row[:n]) <= (row[n] == 0) for row in M[r:])
    x = [Fr(0)] * n
    for i, col in enumerate(piv):
        x[col] = M[i][n]
    return x


def alpha_of(n):
    A = [[V[i][r] for i in range(5)] for r in range(5)] + [[1] * 5]
    a = solve(A, list(n) + [1])
    assert all(x.denominator == 1 for x in a)
    return [int(x) for x in a]


def n_of(a):
    return [sum(a[i] * V[i][r] for i in range(5)) for r in range(5)]


def beta_vec(c):
    a = alpha_of(c)
    return n_of([a[4]] + a[:4])


def kappa_vec(c):
    a = alpha_of(c)
    return sum(i * x for i, x in enumerate(a)) % 5


def beta(lam):
    c, q = abacus(lam)
    return unabacus(beta_vec(c), q)


def kappa(lam):
    return kappa_vec(abacus(lam)[0])


def crankG_vec(c):
    return (c[1] + 3 * c[2] + c[3]) % 5


def th(m):
    m0, m1, m2, m3, m4 = m
    return [m1 + 2 * m2 + 2 * m4 + 1, -m1 - m2 + m3 + m4 + 1, 2 * m1 + m2 + 2 * m3, -2 * m2 - 2 * m3 - m4 - 1, -2 * m1 - m3 - 2 * m4 - 1]


def th_inv(c):
    const = th([0] * 5)
    cols = [[th([1 if i == r else 0 for i in range(5)])[k] - const[k] for k in range(5)] for r in range(5)]
    A = [[cols[r][k] for r in range(5)] for k in range(5)] + [[1] * 5]
    m = solve(A, [c[k] - const[k] for k in range(5)] + [0])
    assert all(x.denominator == 1 for x in m)
    m = [int(x) for x in m]
    assert th(m) == list(c) and sum(m) == 0
    return m


def rot_to(c, k):
    while kappa_vec(c) != k:
        c = beta_vec(c)
    return c


def lemN_inv_vec(c):
    """core vector of size 5j+4 -> core vector mu of size j (Lemma 1 on the crank-4 rotate)"""
    return th_inv(rot_to(c, 4))


def lemN_vec(mu, k):
    """core vector mu of size j, crank k -> core vector of size 5j+4 with crank k"""
    return rot_to(th(mu), k)


W4 = ['1111', '112', '121', '211', '22']


def iota(lam):
    return '1' * lam.count(1) + ''.join('2' + '1' * (j - 2) for j in sorted(x for x in lam if x >= 2))


def comps(n):
    if n == 0:
        yield ''
        return
    for c in comps(n - 1):
        yield '1' + c
    if n >= 2:
        for c in comps(n - 2):
            yield '2' + c


def size(lam):
    return sum(lam)


EMPTY = [()] * 5
