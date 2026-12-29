"""Automatic search of piecewise-linear cranks (row 10, depth-1 data), 13/12/2026.

Data of a partition (Bijection 1, t-abacus): X = (r(core) mod t, m mod t) in F_t^{2t}, m_i = |Q_i|; piece = s mod t,
s = sum m_i. A program of class PL(k) is: for each piece j a k-tuple of F_t-linear forms of X (plus constants).
It is a crank in (Z/t)^k on P_n *piecewise balanced* if on every piece the k-tuple is equidistributed in (Z/t)^k.
Equidistribution of (L_1..L_k) on a piece <=> every nonzero F_t-combination u.L has an equidistributed law
(Fourier on (Z/t)^k) <=> the span of L_1..L_k minus 0 lies in the zero set Z_j of the piece's Fourier transform.
So the search is: zero set of each piece, then the k-dim subspaces inside it (modulo the constant forms R_j).
Usage: python3 search_pl.py t n k [n2 ...]  -> for each n, each piece: |piece|, dim R, #zero lines, max subspace dim.
"""
import itertools
import sys
import numpy as np
from ctk import pvec, cores_upto, from_abacus, rvec


def quot_res_law(t, s):
    """Q[mu] (mu in F_t^t, flattened) = sum over (m_0..m_{t-1}), sum m = s, m = mu mod t, of prod p(m_i)."""
    p = pvec(s)
    L = {(0, ()): 1}
    for i in range(t):
        new = {}
        for (a, mu), v in L.items():
            for m in range(s - a + 1):
                key = (a + m, mu + (m % t,))
                new[key] = new.get(key, 0) + v * p[m]
        L = new
    out = {}
    for (a, mu), v in L.items():
        if a == s:
            out[mu] = v
    return out


def piece_tables(t, n):
    """For each piece j = s mod t: int64 table over F_t^{2t} (r(core) mod t, m mod t)."""
    D = 2 * t
    tabs = {}
    qcache = {}
    for size, c in cores_upto(t, n):
        if (n - size) % t:
            continue
        s = (n - size) // t
        kap = from_abacus(list(c), [()] * t, t)
        r = tuple(x % t for x in rvec(kap, t))
        if s not in qcache:
            q = np.zeros((t,) * t, dtype=np.int64)
            for mu, v in quot_res_law(t, s).items():
                q[mu] = v
            qcache[s] = q
        j = s % t
        if j not in tabs:
            tabs[j] = np.zeros((t,) * D, dtype=np.int64)
        tabs[j][r] += qcache[s]
    return tabs


def zero_set(T, t):
    """Vectors v in F_t^D with sum_x T[x] zeta^{v.x} = 0: FFT candidates, each confirmed by the exact pushforward."""
    D = T.ndim
    F = np.fft.fftn(T.astype(np.float64))
    tot = int(T.sum())
    cand = np.argwhere(np.abs(F) < 1e-6 * tot)
    flat = T.reshape(-1)
    nz = np.nonzero(flat)[0]
    pts = np.array(np.unravel_index(nz, T.shape)).T
    w = flat[nz]
    zs = []
    for v in cand:
        if not v.any():
            continue
        vals = (pts @ v) % t
        law = np.zeros(t, dtype=np.int64)
        np.add.at(law, vals, w)
        if (law == law[0]).all():
            zs.append(tuple(int(x) for x in v))
    return zs


def proj_lines(zs, t):
    """Projective representatives (first nonzero coordinate = 1)."""
    out = set()
    for v in zs:
        f = next(x for x in v if x)
        inv = pow(f, -1, t)
        out.add(tuple((x * inv) % t for x in v))
    return sorted(out)


def subspaces(lines, t, k):
    """All k-dim subspaces whose nonzero vectors are all in the zero set (given as projective lines); returned as
    bases. Greedy extension with canonical ordering (each subspace may appear several times)."""
    L = set(lines)

    def span_ok(basis):
        for coef in itertools.product(range(t), repeat=len(basis)):
            if not any(coef):
                continue
            v = tuple(sum(c * b[i] for c, b in zip(coef, basis)) % t for i in range(len(basis[0])))
            f = next((x for x in v if x), 0)
            if f == 0:
                return False
            inv = pow(f, -1, t)
            if tuple((x * inv) % t for x in v) not in L:
                return False
        return True
    res = [[l] for l in lines]
    for d in range(2, k + 1):
        new = []
        seen = set()
        for b in res:
            for l in lines:
                if l <= b[-1]:
                    continue
                nb = b + [l]
                if span_ok(nb):
                    key = frozenset(nb)
                    if key not in seen:
                        seen.add(key)
                        new.append(nb)
        res = new
        if not res:
            return d - 1, []
    return k, res


if __name__ == '__main__':
    t, k = int(sys.argv[1]), int(sys.argv[3])
    for n in [int(sys.argv[2])] + [int(x) for x in sys.argv[4:]]:
        tabs = piece_tables(t, n)
        for j in sorted(tabs):
            T = tabs[j]
            tot = int(sum(T.reshape(-1)))
            zs = zero_set(T, t)
            lines = proj_lines(zs, t)
            dmax, bases = subspaces(lines, t, k)
            print('t=%d n=%d piece s=%d mod %d: |piece|=%d, zero lines=%d, largest subspace dim found=%d (k=%d), #=%d'
                  % (t, n, j, t, tot, len(lines), dmax, k, len(bases)), flush=True)
            for b in bases[:3]:
                print('   basis', b)
