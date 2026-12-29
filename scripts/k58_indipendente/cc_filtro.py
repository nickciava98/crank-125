import itertools
import numpy as np

P = 7


def partition_numbers(N):
    p = [0] * (N + 1); p[0] = 1
    for n in range(1, N + 1):
        s, k = 0, 1
        while True:
            g1 = k * (3 * k - 1) // 2
            if g1 > n: break
            sg = 1 if k % 2 else -1
            s += sg * p[n - g1]
            g2 = k * (3 * k + 1) // 2
            if g2 <= n: s += sg * p[n - g2]
            k += 1
        p[n] = s
    return p


def ca_types(t):
    out = [('1',)] + [('c', i) for i in range(1, t)]
    out += [('cc', i, k) for i in range(1, t) for k in range(i, t)]
    return out


def qb_types(t):
    out = [('1',)] + [('m', i) for i in range(t)]
    out += [('mm', i, k) for i in range(t) for k in range(i, t)]
    return out


class Quotient:
    """moments mod t of (1, m_i, m_i m_k) over t-tuples of partitions with sum j and b.m = r mod t^2"""

    def __init__(self, t, n):
        self.t, self.M, self.J = t, t * t, n // t
        J, M = self.J, self.M
        pn = partition_numbers(J)
        self.L = 2 * (J + 1)
        self.F = {}
        for b in range(t):
            for kind, w in (('g', 0), ('g1', 1), ('g2', 2)):
                g = np.zeros((M, J + 1))
                for m in range(J + 1):
                    g[(b * m) % M, m] = (pn[m] * m ** w) % t
                self.F[(kind, b)] = self.fft(g[None])[0]

    def fft(self, X):
        return np.fft.rfftn(X, s=(self.M, self.L), axes=(1, 2))

    def ifft(self, Y):
        X = np.fft.irfftn(Y, s=(self.M, self.L), axes=(1, 2))[:, :, :self.J + 1]
        return np.rint(X).astype(np.int64) % self.t

    def table(self, b0):
        t, M, J = self.t, self.M, self.J
        delta = np.zeros((1, M, J + 1)); delta[0, 0, 0] = 1
        st = {('1',): delta[0]}
        for r, b in enumerate(b0):
            keys = list(st)
            Xf = self.fft(np.stack([st[k] for k in keys]))
            prods, newkeys = [], []
            for kk, k in enumerate(keys):
                prods.append(Xf[kk] * self.F[('g', b)]); newkeys.append(k)
            prods.append(Xf[keys.index(('1',))] * self.F[('g1', b)]); newkeys.append(('m', r))
            prods.append(Xf[keys.index(('1',))] * self.F[('g2', b)]); newkeys.append(('mm', r, r))
            for i in range(r):
                prods.append(Xf[keys.index(('m', i))] * self.F[('g1', b)]); newkeys.append(('mm', i, r))
            Y = self.ifft(np.stack(prods))
            st = {k: Y[i] for i, k in enumerate(newkeys)}
        out = np.zeros((J + 1, M, len(qb_types(t))), dtype=np.uint8)
        for i, k in enumerate(qb_types(t)):
            out[:, :, i] = st[k].T
        return out


def combine(t, CA, QB):
    """CA (J+1, M, NA) core moments, QB (J+1, M, NB) quotient moments.
    returns T0 (M,), T1 (M, D), T2 (M, D, D) mod t, D = (t-1) + t; y = (c_1..c_{t-1}, m_0..m_{t-1})"""
    M = t * t
    D = 2 * t - 1
    A = CA.astype(np.float64).transpose(2, 1, 0)  # (NA, M, J+1)
    B = QB.astype(np.float64)                      # (J+1, M, NB)
    NA = A.shape[0]
    P1 = np.einsum('arj,jsb->arsb', A, B[:, :, :1])[..., 0]           # (NA, M, M)
    P2a = np.einsum('rj,jsb->rsb', A[0], B)                           # (M, M, NB)
    P2b = np.einsum('arj,jsb->arsb', A[1:t], B[:, :, 1:t + 1])        # (t-1, M, M, t)
    w = np.arange(M)
    idx = (w[:, None] - w[None, :]) % M  # idx[w, r] = w - r

    def fold(X):  # X[..., r, s, ...] with r,s on axes 0,1 after moving
        return X[w[None, :], idx]  # unused
    r = np.arange(M)

    def fold_rs(X, ra, sa):
        X = np.moveaxis(X, (ra, sa), (0, 1))
        G = X[r[None, :], idx]  # (w, r, ...)
        return np.rint(G.sum(axis=1)).astype(np.int64) % t

    T0 = fold_rs(P1[0], 0, 1)
    T1 = np.zeros((M, D), dtype=np.int64)
    T2 = np.zeros((M, D, D), dtype=np.int64)
    ct = ca_types(t); qt = qb_types(t)
    F1 = fold_rs(P1, 1, 2)      # (w, NA)
    F2a = fold_rs(P2a, 0, 1)    # (w, NB)
    F2b = fold_rs(P2b, 1, 2)    # (w, t-1, t)
    for ia, k in enumerate(ct):
        if k[0] == 'c':
            T1[:, k[1] - 1] = F1[:, ia]
        elif k[0] == 'cc':
            i, kk = k[1] - 1, k[2] - 1
            T2[:, i, kk] = F1[:, ia]; T2[:, kk, i] = F1[:, ia]
    for ib, k in enumerate(qt):
        if k[0] == 'm':
            T1[:, t - 1 + k[1]] = F2a[:, ib]
        elif k[0] == 'mm':
            i, kk = t - 1 + k[1], t - 1 + k[2]
            T2[:, i, kk] = F2a[:, ib]; T2[:, kk, i] = F2a[:, ib]
    for i in range(t - 1):
        for k in range(t):
            T2[:, i, t - 1 + k] = F2b[:, i, k]; T2[:, t - 1 + k, i] = F2b[:, i, k]
    return T0, T1 % t, T2 % t


def system(t, T0, T1, T2):
    """for v = 0..t-1: L_v(x) = l0 + l.x ; Q_v(x) = q0 + q.x + x^T A x  (mod t)"""
    M = t * t
    eqs = []
    for v in range(t):
        ws = [v + t * e for e in range(t)]
        es = np.array([w // t for w in ws])
        S1 = int((es * T0[ws]).sum()) % t
        S2 = int((es * es * T0[ws]).sum()) % t
        Y = T1[ws].sum(axis=0) % t
        EY = (es[:, None] * T1[ws]).sum(axis=0) % t
        YY = T2[ws].sum(axis=0) % t
        eqs.append(((S1, Y), (S2, (2 * EY) % t, YY)))
    return eqs


# ---------------- F_p linear algebra and counting ----------------

def inv(a, p=P):
    return pow(int(a), p - 2, p)


def rref(Mx, p=P, ncols=None):
    Mx = Mx.copy() % p
    rows, cols = Mx.shape
    if ncols is None: ncols = cols
    piv = []
    rI = 0
    for cI in range(ncols):
        if rI >= rows: break
        nz = np.nonzero(Mx[rI:, cI])[0]
        if len(nz) == 0: continue
        k = rI + nz[0]
        Mx[[rI, k]] = Mx[[k, rI]]
        Mx[rI] = (Mx[rI] * inv(Mx[rI, cI], p)) % p
        for rr in range(rows):
            if rr != rI and Mx[rr, cI]:
                Mx[rr] = (Mx[rr] - Mx[rr, cI] * Mx[rI]) % p
        piv.append(cI); rI += 1
    return Mx, piv


def solve_affine(Arows, rhs, d, p=P):
    """solutions of Arows z = rhs in F_p^d: (z0, K) with z = z0 + K w, or None"""
    if len(Arows) == 0:
        return np.zeros(d, dtype=np.int64), np.eye(d, dtype=np.int64)
    Aug = np.concatenate([np.array(Arows, dtype=np.int64).reshape(-1, d), np.array(rhs, dtype=np.int64).reshape(-1, 1)], axis=1) % p
    R, piv = rref(Aug, p, ncols=d)
    for i in range(len(piv), R.shape[0]):
        if R[i, d] % p: return None
    z0 = np.zeros(d, dtype=np.int64)
    for i, c in enumerate(piv): z0[c] = R[i, d]
    free = [c for c in range(d) if c not in piv]
    K = np.zeros((d, len(free)), dtype=np.int64)
    for j, f in enumerate(free):
        K[f, j] = 1
        for i, c in enumerate(piv): K[c, j] = (-R[i, f]) % p
    return z0, K


def subst(poly, z0, K, p=P):
    c, b, A = poly
    c2 = (c + b @ z0 + z0 @ A @ z0) % p
    b2 = ((b + 2 * (A @ z0)) @ K) % p
    A2 = (K.T @ A @ K) % p
    return int(c2), b2, A2


def legendre(a, p=P):
    a = int(a) % p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def diag_form(A, p=P):
    """symmetric A over F_p (p odd): returns (rank, discriminant of nondegenerate part)"""
    A = A.copy() % p
    d = A.shape[0]
    diag = []
    while True:
        dd = A.shape[0]
        if dd == 0: break
        if not A.any(): break
        nzd = [i for i in range(dd) if A[i, i]]
        if not nzd:
            i, k = map(int, np.argwhere(A)[0])
            # e_i <- e_i + e_k gives A_ii + 2A_ik + A_kk = 2A_ik != 0
            T = np.eye(dd, dtype=np.int64); T[k, i] = 1
            A = (T.T @ A @ T) % p
            nzd = [i]
        i = nzd[0]
        a = int(A[i, i]); diag.append(a)
        ai = inv(a, p)
        T = np.eye(dd, dtype=np.int64)
        for k in range(dd):
            if k != i: T[i, k] = (-A[i, k] * ai) % p
        A = (T.T @ A @ T) % p
        keep = [k for k in range(dd) if k != i]
        A = A[np.ix_(keep, keep)]
    disc = 1
    for a in diag: disc = disc * a % p
    return len(diag), disc


def count_one(poly, d, p=P):
    """#zeros of c + b.z + z^T A z over F_p^d"""
    c, b, A = poly
    A = A % p; b = b % p
    if not A.any():
        if b.any(): return p ** (d - 1)
        return p ** d if c % p == 0 else 0
    # is b in column space of 2A?  solve 2A u = b
    sol = solve_affine((2 * A) % p, b, d, p)
    if sol is None:
        return p ** (d - 1)
    u = sol[0]
    # f(z) = (z + u')^T A (z + u') + c - u'^T A u' with 2 A u' = b  -> u' = u
    gamma = int((c - u @ A @ u) % p)
    r, delta = diag_form(A, p)
    # count of Q(z) = -gamma, Q nondegenerate rank r with discriminant delta
    g = (-gamma) % p
    if r % 2 == 0:
        nu = (p - 1) if g == 0 else -1
        N = p ** (r - 1) + nu * p ** ((r - 2) // 2) * legendre(((-1) ** (r // 2)) * delta, p)
    else:
        N = p ** (r - 1) + p ** ((r - 1) // 2) * legendre(((-1) ** ((r - 1) // 2)) * g * delta, p)
    return N * p ** (d - r)


def brute(polys, d, p=P):
    pts = np.array(list(itertools.product(range(p), repeat=d)), dtype=np.int64).reshape(-1, d)
    ok = np.ones(len(pts), dtype=bool)
    for c, b, A in polys:
        val = (c + pts @ b + np.einsum('ni,ij,nj->n', pts, A, pts)) % p
        ok &= val == 0
    return int(ok.sum())


def count_system(lin, quads, d, p=P, brute_max=7, stats=None):
    """lin: list of (c, b) meaning c + b.x = 0; quads: list of (c, b, A). exact #solutions in F_p^d"""
    sol = solve_affine([b for c, b in lin], [(-c) % p for c, b in lin], d, p)
    if sol is None: return 0, 'lin-incons'
    z0, K = sol
    polys = [subst(q, z0, K, p) for q in quads]
    dd = K.shape[1]
    while True:
        iu = np.triu_indices(dd)
        rows = []
        for c, b, A in polys:
            Au = (A + A.T - np.diag(np.diag(A)))[iu] % p  # coefficient of z_i z_k (i<k) is 2A_ik, diag A_ii
            rows.append(np.concatenate([Au, b, [c]]))
        if not rows:
            return p ** dd, 'k0'
        Mx = np.array(rows, dtype=np.int64) % p
        nq = len(iu[0])
        R, piv = rref(Mx, p)
        aff = []
        for row in R:
            if not row.any(): continue
            if row[:nq].any(): continue
            if not row[nq:nq + dd].any():
                return 0, 'const'
            aff.append((int(row[-1]), row[nq:nq + dd]))
        if not aff:
            quad_rows = [row for row in R if row[:nq].any()]
            break
        sol = solve_affine([b for c, b in aff], [(-c) % p for c, b in aff], dd, p)
        z0, K = sol
        polys = [subst(q, z0, K, p) for q in polys]
        dd = K.shape[1]
    # rebuild polys from reduced rows (same ideal span)
    polys2 = []
    for row in quad_rows:
        Au = row[:nq]; b = row[nq:nq + dd]; c = int(row[-1])
        A = np.zeros((dd, dd), dtype=np.int64)
        for (i, k), v in zip(zip(*iu), Au):
            if i == k: A[i, i] = v
            else:
                h = (v * inv(2, p)) % p
                A[i, k] = h; A[k, i] = h
        polys2.append((c, b, A))
    k = len(polys2)
    if k == 0:
        return p ** dd, 'k0'
    if k == 1:
        return count_one(polys2[0], dd, p), 'k1 d=%d' % dd
    if dd <= brute_max:
        return brute(polys2, dd, p), 'k%d brute d=%d' % (k, dd)
    return None, 'k%d d=%d' % (k, dd)


def combine_batch(t, CA, QBs):
    """CA (J+1, M, NA); QBs (nb, J+1, M, NB). returns T0 (nb, M), T1 (nb, M, D), T2 (nb, M, D, D) mod t"""
    M = t * t; D = 2 * t - 1
    nb, J1, _, NB = QBs.shape
    NA = CA.shape[2]
    A = np.ascontiguousarray(CA.astype(np.float32).transpose(2, 1, 0))      # (NA, M, J1)
    B = np.ascontiguousarray(QBs.astype(np.float32).transpose(1, 0, 2, 3))  # (J1, nb, M, NB)
    P1 = (A.reshape(NA * M, J1) @ B[..., 0].reshape(J1, nb * M)).reshape(NA, M, nb, M)
    P2a = (A[0] @ B.reshape(J1, nb * M * NB)).reshape(M, nb, M, NB)
    P2b = (A[1:t].reshape((t - 1) * M, J1) @ np.ascontiguousarray(B[..., 1:t + 1]).reshape(J1, nb * M * t)).reshape(t - 1, M, nb, M, t)
    w = np.arange(M); r = np.arange(M)
    idx = (w[:, None] - r[None, :]) % M

    def fold(X, ra, sa):  # move r->0, s->1, returns (w, ...) summed over r
        X = np.moveaxis(X, (ra, sa), (0, 1))
        G = X[r[None, :], idx]
        return np.rint(G.sum(axis=1)).astype(np.int64) % t
    F1 = fold(P1, 1, 3)    # (w, NA, nb)
    F2a = fold(P2a, 0, 2)  # (w, nb, NB)
    F2b = fold(P2b, 1, 3)  # (w, t-1, nb, t)
    T0 = F1[:, 0, :].T
    T1 = np.zeros((nb, M, D), dtype=np.int64)
    T2 = np.zeros((nb, M, D, D), dtype=np.int64)
    for ia, k in enumerate(ca_types(t)):
        if k[0] == 'c':
            T1[:, :, k[1] - 1] = F1[:, ia, :].T
        elif k[0] == 'cc':
            i, kk = k[1] - 1, k[2] - 1
            T2[:, :, i, kk] = F1[:, ia, :].T; T2[:, :, kk, i] = F1[:, ia, :].T
    for ib, k in enumerate(qb_types(t)):
        if k[0] == 'm':
            T1[:, :, t - 1 + k[1]] = F2a[:, :, ib].T
        elif k[0] == 'mm':
            i, kk = t - 1 + k[1], t - 1 + k[2]
            T2[:, :, i, kk] = F2a[:, :, ib].T; T2[:, :, kk, i] = F2a[:, :, ib].T
    for i in range(t - 1):
        for k in range(t):
            T2[:, :, i, t - 1 + k] = F2b[:, i, :, k].T; T2[:, :, t - 1 + k, i] = F2b[:, i, :, k].T
    return T0, T1, T2
