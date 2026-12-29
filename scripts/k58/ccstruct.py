"""Structured solver for the CC conditions of cc_lift: Q_v(x) = See_v + 2 Sey_v.x + x^T Syy_v x = 0 (mod t), v = 0..t-1,
after the affine conditions (here vacuous: kernel of dimension D).  The quadratic parts live on U = sum_v col(Syy_v),
dim R: in coordinates (u, w) = (Bu x, Bw x) they depend on u only, and for each u the conditions are affine in w.
Returns the exact number of solutions and, if it is at most cap, the solutions themselves."""
import itertools
import numpy as np


def rref(M, t):
    A = M.copy() % t; rows, cols = A.shape; piv = []; r = 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if A[i, c]), None)
        if p is None: continue
        A[[r, p]] = A[[p, r]]; A[r] = A[r] * pow(int(A[r, c]), -1, t) % t
        for i in range(rows):
            if i != r and A[i, c]: A[i] = (A[i] - A[i, c] * A[r]) % t
        piv.append(c); r += 1
        if r == rows: break
    return A[:r], piv


def inv_mod(M, t):
    n = M.shape[0]
    R, piv = rref(np.concatenate([M % t, np.eye(n, dtype=np.int64)], axis=1), t)
    assert piv[:n] == list(range(n)), "singular"
    return R[:, n:] % t


def left_kernel(L, t):
    """rows spanning {k : k L = 0 mod t}"""
    m = L.shape[0]
    R, piv = rref(np.concatenate([L.T % t, np.zeros((L.shape[1], 0), dtype=np.int64)], axis=1), t)
    free = [c for c in range(m) if c not in piv]
    K = np.zeros((len(free), m), dtype=np.int64)
    for k, f in enumerate(free):
        K[k, f] = 1
        for i, c in enumerate(piv): K[k, c] = (-R[i, f]) % t
    return K


def solve_quadratic_system(See, Sey, Syy, t, cap=10 ** 6):
    """See (V,), Sey (V, D), Syy (V, D, D).  Returns (count, solutions or None)."""
    V, D = Sey.shape
    rows = Syy.reshape(V * D, D) % t
    Bu, piv = rref(rows, t); R = Bu.shape[0]
    free = [c for c in range(D) if c not in piv]
    G = np.concatenate([Bu, np.eye(D, dtype=np.int64)[free]], axis=0) % t
    Gi = inv_mod(G, t)
    Mv = np.einsum('ij,vjk,kl->vil', Gi.T, Syy, Gi) % t
    assert not Mv[:, R:, :].any() and not Mv[:, :, R:].any()
    Mv = Mv[:, :R, :R]
    Lnew = (Sey @ Gi) % t
    Lu, Lw = Lnew[:, :R], Lnew[:, R:]
    K = left_kernel((2 * Lw) % t, t)
    rho = Lw.shape[1] - (D - R - (Lw.shape[1] - rref(Lw, t)[0].shape[0])) if Lw.shape[1] else 0
    rankw = rref(Lw, t)[0].shape[0] if Lw.shape[1] else 0
    U = np.indices((t,) * R).reshape(R, -1).T.astype(np.int64) if R else np.zeros((1, 0), dtype=np.int64)
    rhs = (See[None, :] + 2 * U @ Lu.T + np.einsum('ni,vij,nj->nv', U, Mv, U)) % t     # (n, V): need 2 Lw w = -rhs
    ok = ((rhs @ K.T) % t == 0).all(axis=1) if K.shape[0] else np.ones(len(U), dtype=bool)
    nw = t ** (D - R - rankw)
    count = int(ok.sum()) * nw
    if count > cap: return count, None
    sols = []
    if count:
        Rw, pw = rref(np.concatenate([(2 * Lw) % t, np.zeros((V, 1), dtype=np.int64)], axis=1), t)
        fw = [c for c in range(D - R) if c not in pw]
        for u in U[ok]:
            b = (-(See + 2 * Lu @ u + np.einsum('i,vij,j->v', u, Mv, u))) % t
            Rb, pb = rref(np.concatenate([(2 * Lw) % t, b[:, None]], axis=1), t)
            assert (D - R) not in pb
            w0 = np.zeros(D - R, dtype=np.int64)
            for i, c in enumerate(pb): w0[c] = Rb[i, -1]
            Nw = np.zeros((D - R, len(fw)), dtype=np.int64)
            for k, f in enumerate(fw):
                Nw[f, k] = 1
                for i, c in enumerate(pb): Nw[c, k] = (-Rb[i, f]) % t
            for z in itertools.product(range(t), repeat=len(fw)):
                w = (w0 + Nw @ np.array(z, dtype=np.int64)) % t if fw else w0
                x = (Gi @ np.concatenate([u, w])) % t
                sols.append(tuple(int(v) for v in x))
    return count, sols


def check_bruteforce(See, Sey, Syy, t):
    V, D = Sey.shape
    X = np.indices((t,) * D).reshape(D, -1).T.astype(np.int64)
    ok = np.ones(len(X), dtype=bool)
    for v in range(V):
        ok &= (See[v] + 2 * X @ Sey[v] + np.einsum('ni,ni->n', X @ Syy[v], X)) % t == 0
    return {tuple(int(a) for a in x) for x in X[ok]}
