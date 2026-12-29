"""Blind level-1 search on t-cores when F_t^t is too big for an FFT (t = 11), 13/12/2026.
On the smallest n of the progression all partitions are t-cores and there are exactly t of them (n = t - 5 for
t = 5, 7, 11 by the hook formula count p(n) = t): a line u is equidistributed there iff u.x_i are t distinct values.
With d_i = x_i - x_0 (i = 1..t-1) of rank t-1, fixing u.d_1 = 1 (Galois/scalars) every permutation of the remaining
values gives one u modulo the kernel; each candidate is then tested exactly on the next n of the progression
(core laws through Bijection 1). Usage: python3 perm_search.py t n0 n1 [n2 ...]"""
import itertools
import sys
import numpy as np
from ctk import parts, rvec, cores_upto, from_abacus, tuple_counts
from subsp import rref_mod


def solve_mod(A, b, t):
    """One solution of A u = b over F_t (A list of rows), or None."""
    M = [list(r) + [bb] for r, bb in zip(A, b)]
    R, piv = rref_mod(M, t)
    if len(A[0]) in piv:
        return None
    u = [0] * len(A[0])
    for row, c in zip(R, piv):
        u[c] = row[-1]
    return u


_CACHE = {}


def core_data(t, n):
    if (t, n) not in _CACHE:
        rows, w = [], []
        for size, c in cores_upto(t, n):
            if (n - size) % t:
                continue
            s = (n - size) // t
            rows.append(rvec(from_abacus(list(c), [()] * t, t), t))
            w.append(tuple_counts(t, s)[s])
        _CACHE[(t, n)] = (np.array(rows, dtype=np.int64) % t, w)
    return _CACHE[(t, n)]


def core_law(t, n, u):
    rows, w = core_data(t, n)
    vals = (rows @ np.array(u, dtype=np.int64)) % t
    law = [0] * t
    for v, x in zip(vals, w):
        law[int(v)] += x
    return law


if __name__ == '__main__':
    t, n0 = int(sys.argv[1]), int(sys.argv[2])
    rest = [int(x) for x in sys.argv[3:]]
    X = [tuple(x % t for x in rvec(l, t)) for l in parts(n0)]
    assert len(X) == t, len(X)
    Dm = [tuple((a - b) % t for a, b in zip(x, X[0])) for x in X[1:]]
    rk = len(rref_mod(Dm, t)[0])
    print('t=%d n0=%d: %d partitions, rank of differences %d' % (t, n0, len(X), rk), flush=True)
    cand = set()
    for perm in itertools.permutations(range(2, t)):
        b = [1] + list(perm)
        u = solve_mod(Dm, b, t)
        if u is None:
            continue
        # normalise modulo the kernel of Dm: kernel = forms constant on X; we keep the canonical solution
        cand.add(tuple(u))
    print('candidates at n0 (modulo forms constant on the cores of n0):', len(cand), flush=True)
    surv = sorted(cand)
    for n in rest:
        surv = [u for u in surv if len(set(core_law(t, n, u))) == 1]
        print('surviving at n=%d: %d' % (n, len(surv)), surv[:5], flush=True)
