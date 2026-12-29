"""k-dimensional subspaces inside the Fourier zero set of an integer law on F_t^D (vectorised), 13/12/2026.

zero_subspaces(T, t, k): T int64 array of shape (t,)*D (a law on F_t^D). Returns (R, list of bases) where R is
the space of forms constant on the support of T and the bases span (modulo R) all k-dim subspaces U with
sum_x T[x] zeta^{u.x} = 0 for every u in U - {0}. Each returned subspace is re-checked exactly (integer
pushforward law on (Z/t)^k uniform), so a float false zero cannot survive; a float false nonzero is impossible
(an exact zero evaluates to rounding noise, far below the threshold)."""
import itertools
import numpy as np


def rref_mod(rows, t):
    M = [list(r) for r in rows]
    piv = []
    r = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        p = next((i for i in range(r, len(M)) if M[i][c] % t), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], -1, t)
        M[r] = [(x * inv) % t for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % t:
                f = M[i][c]
                M[i] = [(a - f * b) % t for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    return M[:r], piv


def exact_uniform(T, t, basis):
    """Integer check: pushforward of T by x -> (b.x)_b on (Z/t)^k is uniform."""
    flat = T.reshape(-1)
    nz = np.nonzero(flat)[0]
    pts = np.array(np.unravel_index(nz, T.shape)).T
    code = np.zeros(len(nz), dtype=np.int64)
    for b in basis:
        code = code * t + (pts @ np.array(b)) % t
    law = np.zeros(t ** len(basis), dtype=np.int64)
    np.add.at(law, code, flat[nz])
    return bool((law == law[0]).all())


def zero_subspaces(T, t, k, rel_tol=1e-7, max_report=10 ** 6):
    D = T.ndim
    F = np.fft.fftn(T.astype(np.float64))
    tot = float(T.sum())
    A = np.abs(F)
    Z = A < rel_tol * tot
    const = np.argwhere(np.abs(A - tot) < rel_tol * tot)
    R, piv = rref_mod([tuple(int(x) for x in v) for v in const if v.any()], t) if len(const) > 1 else ([], [])
    free = [c for c in range(D) if c not in piv]
    d = len(free)
    # quotient: vectors supported on the free coordinates
    digits = np.array(list(itertools.product(range(t), repeat=d)), dtype=np.int64) if d else np.zeros((1, 0), np.int64)
    full = np.zeros((len(digits), D), dtype=np.int64)
    full[:, free] = digits
    strides = t ** np.arange(D - 1, -1, -1)
    Zq = Z.reshape(-1)[full @ strides]
    qstr = t ** np.arange(d - 1, -1, -1)

    def idx(dg):
        return (dg % t) @ qstr
    first = np.array([next((x for x in row if x), 0) for row in digits]) if d else np.array([0])
    is_line = (first == 1) & Zq
    lines = np.nonzero(is_line)[0]
    res = [[int(a)] for a in lines]
    for dim in range(2, k + 1):
        new = set()
        for B in res:
            # all vectors of span(B) (nonzero ones), as digit rows
            Bd = digits[B]
            span = [sum(c * Bd[i] for i, c in enumerate(coef)) for coef in itertools.product(range(t), repeat=len(B))]
            ok = is_line.copy()
            for v in span:
                ok &= Zq[idx(digits + v)]
            for c in np.nonzero(ok)[0]:
                new.add(tuple(sorted(B + [int(c)])))
            if len(new) > max_report:
                break
        # keep one basis per subspace: canonical = sorted set of its projective lines
        canon = {}
        for B in new:
            Bd = digits[list(B)]
            pts = set()
            for coef in itertools.product(range(t), repeat=len(B)):
                v = sum(c * Bd[i] for i, c in enumerate(coef)) % t
                if v.any():
                    f = next(x for x in v if x)
                    pts.add(int(idx((v * pow(int(f), -1, t)) % t)))
            canon[tuple(sorted(pts))] = list(B)
        res = list(canon.values())
        if not res:
            return R, free, dim - 1, []
    bases = []
    for B in res:
        vecs = [tuple(int(x) for x in full[b]) for b in B]
        bases.append((vecs, exact_uniform(T, t, vecs)))
    return R, free, k, bases
