"""Count-congruence (CC) lift test for Theorem G at level t^2 (row 6: 343 at n = 2301; control t = 5, n = 124).

Statistic s = a.c + b.m (mod t^2), c = t-core charges (a_0 = 0), m = sizes of the t-quotient components.
Write a = a0 + t*alpha, b = b0 + t*beta with 0 <= a0, b0 < t and (a0, multiset b0) a level-t survivor.
With s0 = a0.c + b0.m (integers) and s' = alpha.c + beta.m: s = s0 + t*s'.  On the cell X_v = {s0 = v mod t},
s mod t^2 = v + t*((e + s') mod t), e = digit of s0 mod t^2.  If s is equidistributed mod t^2 on P_n and
all counts #{s = w mod t^2} equal p(n)/t^2, then sum_u u^k N_{v+tu} = (p(n)/t^2) sum_u u^k = 0 (mod t) for k <= t-2
(t^3 | p(n) is not needed), hence for each v and k = 1, 2:
    L_v(x) = sum_{X_v} (e + s')   = 0 (mod t)     (affine in x = (alpha_1..alpha_{t-1}, beta_0..beta_{t-1}))
    Q_v(x) = sum_{X_v} (e + s')^2 = 0 (mod t)     (quadratic in x)
All sums are computed exactly modulo t from the core moments (cmom) and the quotient moments (generating functions).
Usage: cc_lift.py t n survivors.pkl outprefix [nproc]"""
import sys, os, pickle, subprocess, itertools, time
import numpy as np
from multiprocessing import Pool
from ccstruct import solve_quadratic_system
CAP = int(os.environ.get("CC_CAP", 200000))

HERE = os.path.dirname(os.path.abspath(__file__))
t, n = int(sys.argv[1]), int(sys.argv[2])
SURV, OUT = sys.argv[3], sys.argv[4]
NPROC = int(sys.argv[5]) if len(sys.argv) > 5 else 4
J = n // t; T2 = t * t
KA = 1 + (t - 1) + (t - 1) * t // 2
KB = 1 + t + t * (t + 1) // 2
D = (t - 1) + t
PA = [(k, l) for k in range(t - 1) for l in range(k, t - 1)]     # indices into u = (c_1..c_{t-1})
PB = [(i, l) for i in range(t) for l in range(i, t)]

pm = [1] + [0] * J
for k in range(1, J + 1):
    for i in range(k, J + 1): pm[i] += pm[i - k]
pmt = np.array([x % t for x in pm], dtype=np.int64)
pfull = [1] + [0] * n
for k in range(1, n + 1):
    for i in range(k, n + 1): pfull[i] += pfull[i - k]
PN = pfull[n]


def conv(X, Y):
    """X, Y: (J+1, T2) arrays mod t; product truncated in y (sizes) and cyclic in z (residues mod T2)."""
    L = 2 * (J + 1)
    FX = np.fft.fft2(X, s=(L, T2)); FY = np.fft.fft2(Y, s=(L, T2))
    Z = np.real(np.fft.ifft2(FX * FY))[:J + 1]
    R = np.rint(Z)
    assert np.max(np.abs(Z - R)) < 0.05
    return R.astype(np.int64) % t


def quotient_moments(b0):
    """B[j, r, kb] mod t: over t-tuples of partitions with sizes m, sum m = j, b0.m = r mod T2, weight 1,
    kb = (1, m_i, m_i m_l (i <= l))."""
    f, g, h = [], [], []
    for x in b0:
        F = np.zeros((J + 1, T2), dtype=np.int64); G = F.copy(); H = F.copy()
        for m in range(J + 1):
            r = (x * m) % T2
            F[m, r] = pmt[m]; G[m, r] = pmt[m] * m % t; H[m, r] = pmt[m] * m * m % t
        f.append(F); g.append(G); h.append(H)

    def prod(arrs):
        acc = arrs[0]
        for A in arrs[1:]: acc = conv(acc, A)
        return acc
    B = np.zeros((J + 1, T2, KB), dtype=np.int64)
    B[:, :, 0] = prod(f)
    for i in range(t):
        B[:, :, 1 + i] = prod([g[i]] + [f[q] for q in range(t) if q != i])
    for idx, (i, l) in enumerate(PB):
        if i == l: arrs = [h[i]] + [f[q] for q in range(t) if q != i]
        else: arrs = [g[i], g[l]] + [f[q] for q in range(t) if q not in (i, l)]
        B[:, :, 1 + t + idx] = prod(arrs)
    return B


def core_moments(alist):
    fn = OUT + f"_cmom_{t}_{n}.bin"
    if not os.path.exists(fn):
        lst = OUT + "_alist.txt"
        with open(lst, "w") as fh:
            for a in alist: fh.write(" ".join(map(str, a)) + "\n")
        subprocess.run([os.path.join(HERE, "cmom"), str(t), str(n), lst, fn, str(NPROC)], check=True)
    return np.fromfile(fn, dtype=np.uint8).reshape(len(alist), J + 1, T2, KA)


def solve_mod(Mx, rhs):
    """All solutions of Mx x = rhs mod t: (x0, N) with columns of N a basis of the kernel, or None."""
    A = np.concatenate([Mx % t, (rhs % t)[:, None]], axis=1).astype(np.int64)
    rows, cols = A.shape; piv = []; r = 0
    for cidx in range(cols - 1):
        p = next((i for i in range(r, rows) if A[i, cidx] % t), None)
        if p is None: continue
        A[[r, p]] = A[[p, r]]
        A[r] = A[r] * pow(int(A[r, cidx]), -1, t) % t
        for i in range(rows):
            if i != r and A[i, cidx]: A[i] = (A[i] - A[i, cidx] * A[r]) % t
        piv.append(cidx); r += 1
        if r == rows: break
    if any(A[i, -1] % t for i in range(r, rows)): return None
    x0 = np.zeros(cols - 1, dtype=np.int64)
    for i, cidx in enumerate(piv): x0[cidx] = A[i, -1]
    free = [q for q in range(cols - 1) if q not in piv]
    N = np.zeros((cols - 1, len(free)), dtype=np.int64)
    for k, fcol in enumerate(free):
        N[fcol, k] = 1
        for i, cidx in enumerate(piv): N[cidx, k] = (-A[i, fcol]) % t
    return x0, N


def pair_data(Ahat, Bhat):
    """Exact moment sums per w = s0 mod T2 (mod t): cnt[w], Y1[w, D], Y2[w, D, D]."""
    X1 = np.einsum('jfa,jf->fa', Ahat, Bhat[:, :, 0])           # cnt, u, uu
    X2 = np.einsum('jf,jfb->fb', Ahat[:, :, 0], Bhat)            # cnt, m, mm
    X3 = np.einsum('jfa,jfb->fab', Ahat[:, :, 1:t], Bhat[:, :, 1:t + 1])
    def back(X):
        Z = np.fft.ifft(X, axis=0); R = np.rint(Z.real)
        assert np.max(np.abs(Z.real - R)) < 0.05 and np.max(np.abs(Z.imag)) < 0.05
        return R.astype(np.int64) % t
    X1, X2, X3 = back(X1), back(X2), back(X3)
    cnt = X1[:, 0]
    Y1 = np.concatenate([X1[:, 1:t], X2[:, 1:t + 1]], axis=1)
    Y2 = np.zeros((T2, D, D), dtype=np.int64)
    for idx, (k, l) in enumerate(PA):
        Y2[:, k, l] = Y2[:, l, k] = X1[:, t + idx]
    for idx, (i, l) in enumerate(PB):
        Y2[:, t - 1 + i, t - 1 + l] = Y2[:, t - 1 + l, t - 1 + i] = X2[:, 1 + t + idx]
    Y2[:, :t - 1, t - 1:] = X3; Y2[:, t - 1:, :t - 1] = np.transpose(X3, (0, 2, 1))
    return cnt, Y1, Y2


ZCACHE = {}
def zgrid(d):
    if d not in ZCACHE:
        ZCACHE[d] = np.indices((t,) * d, dtype=np.int8).reshape(d, -1).T.copy() if d else np.zeros((1, 0), dtype=np.int8)
    return ZCACHE[d]
MAXD = int(os.environ.get("CC_MAXD", 8))


def cc_test(cnt, Y1, Y2):
    """Return (rank, list of surviving x) for the conditions L_v = Q_v = 0 (mod t), v = 0..t-1."""
    w = np.arange(T2); e = w // t; v = w % t
    Se = np.array([(e * cnt)[v == q].sum() for q in range(t)]) % t
    See = np.array([(e * e * cnt)[v == q].sum() for q in range(t)]) % t
    Sy = np.array([Y1[v == q].sum(0) for q in range(t)]) % t
    Sey = np.array([(e[:, None] * Y1)[v == q].sum(0) for q in range(t)]) % t
    Syy = np.array([Y2[v == q].sum(0) for q in range(t)]) % t
    sol = solve_mod(Sy, -Se)
    if sol is None: return None, []
    x0, N = sol; d = N.shape[1]
    See2 = np.array([(See[q] + 2 * x0 @ Sey[q] + x0 @ Syy[q] @ x0) % t for q in range(t)])
    Sey2 = np.array([(N.T @ (Sey[q] + Syy[q] @ x0)) % t for q in range(t)])
    Syy2 = np.array([(N.T @ Syy[q] @ N) % t for q in range(t)])
    count, zs = solve_quadratic_system(See2, Sey2, Syy2, t, cap=CAP)
    if zs is None: return d, ('BIG', count)
    return d, [tuple(int(v) for v in (x0 + N @ np.array(z, dtype=np.int64)) % t) for z in zs]


def qjob(b0):
    return quotient_moments(b0).astype(np.uint8)


def job(args):
    ia, a0, blist = args
    A = CORE[ia].astype(np.float64)
    Ahat = np.fft.fft(A, axis=1)
    res = []; ranks = []
    for b0 in blist:
        B = QM[QI[b0]]
        Bhat = np.fft.fft(B.astype(np.float64), axis=1)
        cnt, Y1, Y2 = pair_data(Ahat, Bhat)
        assert cnt.sum() % t == PN % t
        d, xs = cc_test(cnt, Y1, Y2)
        ranks.append(d)
        if isinstance(xs, tuple): res.append((a0, b0, 'BIG', xs[1]))
        else:
            for x in xs: res.append((a0, b0, tuple(x[:t - 1]), tuple(x[t - 1:])))
    return ia, res, ranks


if __name__ == "__main__":
    t0 = time.time()
    S = pickle.load(open(SURV, "rb"))
    alist = sorted(S)
    print(f"t={t} n={n} p(n) mod t^3 = {PN % t**3}  forms {len(alist)}  pairs {sum(len(S[a]) for a in alist)}", flush=True)
    # Sum_u u^k = 0 (mod t) for 1 <= k <= t - 2, so the CC conditions k = 1, 2 hold as soon as the t^2 classes are
    # equal (= p(n)/t^2), whether or not t^3 | p(n) (for t = 11, n = 116: p(n)/121 = 4 mod 11).
    assert PN % (t * t) == 0 and t >= 5
    CORE = core_moments(alist)
    print(f"core moments ready [{time.time()-t0:.0f}s]", flush=True)
    import multiprocessing as mp
    allb = sorted({b for a in alist for b in S[a]}); QI = {b: i for i, b in enumerate(allb)}
    qfn = OUT + f"_qmom_{t}_{n}.npy"
    if os.path.exists(qfn): QM = np.load(qfn)
    else:
        with mp.get_context("fork").Pool(NPROC) as pool: QM = np.stack(pool.map(qjob, allb, chunksize=8))
        np.save(qfn, QM)
    print(f"quotient moments ready ({len(allb)} multisets) [{time.time()-t0:.0f}s]", flush=True)
    jobs = []
    for ia, a in enumerate(alist):
        bs = sorted(S[a])
        for k in range(0, len(bs), 60): jobs.append((ia, a, bs[k:k + 60]))
    surv = []; rk = {}; done = 0
    import multiprocessing as mp
    with mp.get_context("fork").Pool(NPROC) as pool:
        for ia, res, ranks in pool.imap_unordered(job, jobs):
            surv += res; done += 1
            for d in ranks: rk[d] = rk.get(d, 0) + 1
            if done % 50 == 0:
                print(f"  {done}/{len(jobs)} jobs, survivors {len(surv)}, kernel dims {sorted(rk.items(), key=str)} [{time.time()-t0:.0f}s]", flush=True)
    pickle.dump(surv, open(OUT + "_surv.pkl", "wb"))
    big = [s for s in surv if s[2] == 'BIG']
    print(f"done: CC survivors {len(surv) - len(big)}, pairs with kernel too big {len(big)}; kernel dims {sorted(rk.items(), key=str)} [{time.time()-t0:.0f}s]", flush=True)
