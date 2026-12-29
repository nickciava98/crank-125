# Mod 125 sul lato partizioni: scrittura iterata e i generatori delle parti chiuse senza scelte.
# lambda <-> (c, D = (d_0..d_4), q = (q_{i,a})): c 5-nucleo, Q_i = unabacus(d_i, q_i) il 5-quoziente.
import os
import pickle
import random
from fractions import Fraction as Fr
from clib import *

HERE = os.path.dirname(os.path.abspath(__file__))
_g = pickle.load(open(os.path.join(HERE, '..', 'ramo-F', 'generatori.pkl'), 'rb'))
GEN = {r: ([[Fr(t) for t in row] for row in A], [Fr(t) for t in v]) for r, (A, v) in _g.items()}


def dec(l):
    c, Q = abacus(l)
    inner = [abacus(tuple(P)) for P in Q]
    return list(c), [list(x[0]) for x in inner], [[tuple(p) for p in x[1]] for x in inner]


def rec(c, D, q):
    return unabacus(c, [unabacus(D[i], q[i]) for i in range(5)])


def vsize(c):
    return int(csize(c))


def mprime(q):
    return sum(sum(p) for row in q for p in row)


def G_pair(x, y, r):
    """Teorema G: g_r sulla coppia di vettori-nucleo (x, y), taglia totale = r (mod 5)"""
    A, v = GEN[r]
    z = list(x) + list(y)
    w = [sum(Fr(z[i]) * A[i][k] for i in range(10)) + v[k] for k in range(10)]
    assert all(t.denominator == 1 for t in w)
    w = [int(t) for t in w]
    assert vsize(w[:5]) + vsize(w[5:]) == vsize(x) + vsize(y)
    return w[:5], w[5:]


def birank(x, y):
    return (crankG_vec(x) + 2 * crankG_vec(y)) % 5


def case_of(l, decomp='A'):
    """decomposizione A: H | C = 0 (C0, C0const) | resto C != 0.
    decomposizione B: H | almeno due coppie buone (coppie2) | resto: una sola coppia buona (residuo, 12 classi)."""
    c, D, q = dec(l)
    if mprime(q) % 5:
        return 'H'
    if decomp == 'A':
        C = sum(vsize(d) for d in D)
        if C % 5 == 0:
            return 'C0const' if all(d == D[0] for d in D) else 'C0'
        return 'restoA'
    mu = lemN_inv_vec(c)
    p = pair_residues(mu, D)
    return 'coppie2' if sum(1 for x in p if x >= 2) >= 2 else 'residuo'


DECOMP = {'H': 'A', 'C0': 'A', 'C0const': 'A', 'restoA': 'A', 'coppie2': 'B', 'residuo': 'B'}


def pair_residues(mu, D):
    six = [mu] + D
    return [(vsize(six[2 * k]) + vsize(six[2 * k + 1])) % 5 for k in range(3)]


# ---- generatori, per caso ------------------------------------------------------------
def beta_c(l):
    c, D, q = dec(l)
    return rec(beta_vec(c), D, q)


def rho_out(l):
    c, D, q = dec(l)
    return rec(c, D, [q[(i - 1) % 5] for i in range(5)])


def rho_in(l):
    c, D, q = dec(l)
    return rec(c, D, [[q[i][(a - 1) % 5] for a in range(5)] for i in range(5)])


def beta_mu(l):
    c, D, q = dec(l)
    mu = lemN_inv_vec(c)
    return rec(lemN_vec(beta_vec(mu), kappa_vec(c)), D, q)


def rho_D(l):
    c, D, q = dec(l)
    return rec(c, [D[(i - 1) % 5] for i in range(5)], q)


def G_const(l):
    c, D, q = dec(l)
    mu = lemN_inv_vec(c)
    mu1 = lemN_inv_vec(mu)
    a, d = G_pair(mu1, D[0], 4)
    mu_new = lemN_vec(a, kappa_vec(mu))
    return rec(lemN_vec(mu_new, kappa_vec(c)), [d] * 5, q)


def G_pairs(l, which):
    """Teorema G sulla which-esima coppia buona fra (mu,d0),(d1,d2),(d3,d4)"""
    c, D, q = dec(l)
    mu = lemN_inv_vec(c)
    six = [mu] + D
    p = pair_residues(mu, D)
    k = [i for i in range(3) if p[i] >= 2][which]
    x, y = G_pair(six[2 * k], six[2 * k + 1], p[k])
    six[2 * k], six[2 * k + 1] = x, y
    return rec(lemN_vec(six[0], kappa_vec(c)), six[1:], q)


GENS = {
    'H': (beta_c, rho_out, rho_in),
    'C0': (beta_c, beta_mu, rho_D),
    'C0const': (beta_c, beta_mu, G_const),
    'coppie2': (beta_c, lambda l: G_pairs(l, 0), lambda l: G_pairs(l, 1)),
}


def labels(l, case):
    c, D, q = dec(l)
    if case == 'H':
        return (kappa_vec(c), sum(i * sum(map(sum, q[i])) for i in range(5)) % 5,
                sum(a * sum(q[i][a]) for i in range(5) for a in range(5)) % 5)
    mu = lemN_inv_vec(c)
    if case == 'C0':
        return (kappa_vec(c), kappa_vec(mu), None)
    if case == 'C0const':
        return (kappa_vec(c), kappa_vec(mu), birank(lemN_inv_vec(mu), D[0]))
    six = [mu] + D
    p = pair_residues(mu, D)
    ks = [i for i in range(3) if p[i] >= 2][:2]
    return (kappa_vec(c),) + tuple(birank(six[2 * k], six[2 * k + 1]) for k in ks)


# ---- campionamento ---------------------------------------------------------------------
_PT = {}


def pcount(n, m):
    if n == 0:
        return 1
    if m == 0:
        return 0
    key = (n, m)
    if key not in _PT:
        _PT[key] = sum(pcount(n - k, k) for k in range(1, min(n, m) + 1))
    return _PT[key]


def rand_partition(n, rng, m=None):
    if m is None:
        m = n
    out = []
    while n > 0:
        x = rng.randrange(pcount(n, min(n, m)))
        for k in range(min(n, m), 0, -1):
            c = pcount(n - k, k)
            if x < c:
                out.append(k)
                n -= k
                m = k
                break
            x -= c
    return tuple(out)


_CORES = {}


def cores_of(s):
    if not _CORES:
        import itertools
        for c in itertools.product(range(-11, 12), repeat=4):
            c = list(c) + [-sum(c)]
            t = vsize(c)
            if t <= 200:
                _CORES.setdefault(t, []).append(c)
    return _CORES.get(s, [])
