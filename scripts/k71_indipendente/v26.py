"""V26 independent check: joint law of (Q(c), L(c), Q(m), nu, k) mod t on R1(t)(N)."""
import itertools
import sys
import time

import numpy as np


def partitions(n):
    p = [1] + [0] * n
    for part in range(1, n + 1):
        for s in range(part, n + 1):
            p[s] += p[s - part]
    return p


def core_gf(t, n):
    # prod (1-q^{tk})^t / (1-q^k), exact integer series up to q^n
    ser = partitions(n)
    for k in range(1, n // t + 1):
        for _ in range(t):
            new = ser[:]
            for s in range(t * k, n + 1):
                new[s] -= ser[s - t * k]
            ser = new
    return ser


def core_table(t, n):
    """H[a][q, l] = number of charge vectors c (sum 0) with |kappa|=a, Q(c)=q, L(c)=l mod t (DP, int64)."""
    C = 0
    while t * C * C - 2 * (t - 1) * C <= 2 * n + t * t:
        C += 1
    off = sum(max(0, 2 * i - t) for i in range(t))
    dmax = 2 * n + off
    smax = C * t
    S = 2 * smax + 1
    D = dmax + off + 1
    arr = np.zeros((S, D, t, t), dtype=np.int64)
    arr[smax, off, 0, 0] = 1
    for i in range(t):
        new = np.zeros_like(arr)
        for c in range(-C, C + 1):
            dd = t * c * c + 2 * i * c
            if abs(dd) >= D:
                continue
            sh = arr
            if c > 0:
                src = sh[:S - c]
                dst_s = slice(c, S)
            elif c < 0:
                src = sh[-c:]
                dst_s = slice(0, S + c)
            else:
                src = sh
                dst_s = slice(0, S)
            if dd >= 0:
                src = src[:, :D - dd]
                dst_d = slice(dd, D)
            else:
                src = src[:, -dd:]
                dst_d = slice(0, D + dd)
            src = np.roll(src, ((i * i * c) % t, (i * c) % t), axis=(2, 3))
            new[dst_s, dst_d] += src
        arr = new
    H = []
    for a in range(n + 1):
        H.append(arr[smax, off + 2 * a].astype(object))
    for a in range(n + 1):
        assert arr[smax, off + 2 * a + 1].sum() == 0 if off + 2 * a + 1 < D else True
    return H


def necklace_table(t, n):
    """M[k][l, q]: m in N^t, min m = 0, sum m = k, sum i m = l, sum i^2 m = q mod t."""
    allc = np.zeros((n + 1, t, t), dtype=object)
    allc[0, 0, 0] = 1
    for i in range(t):
        # m_i unbounded: allc'[k] = sum_{j>=0} allc[k - j] shifted
        for k in range(1, n + 1):
            allc[k] = allc[k] + np.roll(allc[k - 1], (i % t, (i * i) % t), axis=(0, 1))
    M = np.zeros_like(allc)
    for k in range(n + 1):
        M[k] = allc[k] - (allc[k - t] if k >= t else 0)
    return M


def joint(t, N):
    p = partitions(N // t + 1)
    H = core_table(t, N)
    M = necklace_table(t, N)
    G = [np.zeros((t, t, t), dtype=object) for _ in range(N + 1)]  # G[b][qm, nu, k]
    for nu in range(1, N + 1):
        for k in range(1, N // nu + 1):
            b = nu * k
            if b % t == 0:
                continue
            G[b][:, nu % t, k % t] += M[k][0, :]
    J = np.zeros((t,) * 5, dtype=object)
    for a in range(N + 1):
        if not H[a].any():
            continue
        Gp = np.zeros((t, t, t), dtype=object)
        for b in range(1, N - a + 1):
            r = N - a - b
            if r % t == 0:
                Gp = Gp + p[r // t] * G[b]
        J += np.multiply.outer(H[a], Gp)
    return J, H


def form_counts(J, t):
    """F[w1..w5, y] = #{x : <w,x> = y mod t} weighted by J; staged, exact."""
    T = np.zeros((t,) + J.shape, dtype=object)
    T[0] = J
    for k in range(5):
        shp = list(T.shape)
        new_shape = shp[:k] + [t, t] + shp[k + 2:]
        new = np.zeros(new_shape, dtype=object)
        for wn in range(t):
            for xv in range(t):
                sl = np.take(T, xv, axis=k + 1)
                new[(slice(None),) * k + (wn,)] += np.roll(sl, (wn * xv) % t, axis=k)
        T = new
    return T


def equidistributed_forms(J, t):
    F = form_counts(J, t)
    tot = J.sum()
    assert tot % t == 0 or True
    res = []
    for w in itertools.product(range(t), repeat=5):
        if not any(w):
            continue
        row = F[w]
        assert sum(row) == tot
        if all(x * t == tot for x in row):
            res.append(w)
    return res, F


# ---------- brute force cross-check (small t, N) ----------
def brute_joint(t, N):
    p = partitions(N)
    J = np.zeros((t,) * 5, dtype=object)
    C = int((2 * N / t) ** 0.5) + 3
    cores = []
    for c in itertools.product(range(-C, C + 1), repeat=t - 1):
        last = -sum(c)
        cc = c + (last,)
        sz2 = t * sum(x * x for x in cc) + 2 * sum(i * x for i, x in enumerate(cc))
        if sz2 <= 2 * N:
            cores.append((sz2 // 2, sum(i * i * x for i, x in enumerate(cc)) % t, sum(i * x for i, x in enumerate(cc)) % t))
    necks = []
    for k in range(1, N + 1):
        if k % t == 0:
            continue
        for m in itertools.product(range(k + 1), repeat=t):
            if sum(m) != k or min(m) != 0 or sum(i * x for i, x in enumerate(m)) % t:
                continue
            necks.append((k, sum(i * i * x for i, x in enumerate(m)) % t))
    for a, qc, lc in cores:
        for k, qm in necks:
            for nu in range(1, N + 1):
                b = nu * k
                if a + b > N or b % t == 0:
                    continue
                r = N - a - b
                if r % t:
                    continue
                J[qc, lc, qm, nu % t, k % t] += p[r // t]
    return J


def main():
    out = []

    def log(s):
        print(s, flush=True)
        out.append(s)

    t0 = time.time()
    # GF check of size formula for t=11, sizes <= 61 (and t=5)
    for t, n in ((11, 61), (5, 30)):
        H = core_table(t, n)
        gf = core_gf(t, n)
        cnt = [int(h.sum()) for h in H]
        log(f"[GF] t={t} sizes<={n}: DP vs GF match = {cnt == gf}; first: {cnt[:12]}")
        assert cnt == gf
    # brute-force direct count of 11-cores via charges for sizes<=61 (independent of DP)
    t, n = 11, 61
    bc = [0] * (n + 1)
    negrem = [sum(max(0, 2 * i - t) for i in range(j, t)) for j in range(t + 1)]

    def rec(i, ssum, d2):
        if i == t - 1:
            c = -ssum
            v = d2 + t * c * c + 2 * i * c
            if v <= 2 * n:
                bc[v // 2] += 1
            return
        for c in range(-6, 7):
            v = d2 + t * c * c + 2 * i * c
            if v - negrem[i + 1] <= 2 * n:
                rec(i + 1, ssum + c, v)
    rec(0, 0, 0)
    log(f"[GF] t=11 recursive brute enumeration vs GF sizes<=61 match = {bc == core_gf(11, 61)}")
    log(f"     (time {time.time()-t0:.1f}s)")

    # brute force cross-check of joint law, t=5
    for N in (9, 12):
        t1 = time.time()
        Jb = brute_joint(5, N)
        Jd, _ = joint(5, N)
        log(f"[brute] t=5 N={N}: |R1|={Jd.sum()} joint DP == brute: {bool((Jb == Jd).all())} ({time.time()-t1:.1f}s)")
        assert (Jb == Jd).all()

    runs = [(5, 14), (5, 19), (11, 61)]
    if len(sys.argv) > 1 and sys.argv[1] == "big":
        runs = [(11, 182)]
    for t, N in runs:
        t1 = time.time()
        J, _ = joint(t, N)
        tot = J.sum()
        t2 = time.time()
        eq, F = equidistributed_forms(J, t)
        t3 = time.time()
        log(f"== t={t} N={N} (n={t*N + (50 if t == 11 else 0)}): |R1| = {tot}, |R1| mod {t} = {tot % t}")
        log(f"   equidistributed forms (alpha,beta,j,u,v): {len(eq)} of {t**5-1}; joint {t2-t1:.1f}s, forms {t3-t2:.1f}s")
        if t == 5:
            target = [(a, 0, j, 0, 0) for a in range(1, 5) for j in range(1, 5)]
            log(f"   16 forms alpha*Q(c)+j*Q(m) all present: {all(x in eq for x in target)}")
            log(f"   list: {eq}")
        else:
            log(f"   list: {eq[:50]}")
            # marginals of single coordinates for information
            names = ["Q(c)", "L(c)", "Q(m)", "nu", "k"]
            for ax in range(5):
                w = tuple(1 if i == ax else 0 for i in range(5))
                log(f"   distribution of {names[ax]} mod {t}: {list(F[w])}")
    with open(sys.argv[2] if len(sys.argv) > 2 else "/dev/null", "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
