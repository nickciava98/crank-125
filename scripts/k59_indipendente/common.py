import itertools
import os
import subprocess

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def partition_numbers(N):
    p = [0] * (N + 1)
    p[0] = 1
    for k in range(1, N + 1):
        for m in range(k, N + 1):
            p[m] += p[m - k]
    return p


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def abacus(lam, t):
    """Charges c_k and quotient sizes m_k, wire = (lam_i - i) mod t."""
    L = len(lam)
    N = ((L // t) + 1) * t
    xs = [(lam[i - 1] if i <= L else 0) - i for i in range(1, N + 1)]
    beads = set(xs)
    cnt = [0] * t
    for x in xs:
        cnt[x % t] += 1
    c = [cnt[k] - N // t for k in range(t)]
    m = [0] * t
    top = max(xs)
    for k in range(t):
        above = 0
        for pos in range(top, -N - 1, -1):
            if pos % t != k:
                continue
            if pos in beads:
                above += 1
            else:
                m[k] += above
    return c, m


def core_size(c, t):
    two = t * sum(x * x for x in c) + 2 * sum(k * x for k, x in enumerate(c))
    assert two % 2 == 0
    return two // 2


def hooks_divisible(lam, t):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    cnt = 0
    for i, row in enumerate(lam):
        for j in range(row):
            h = row - j + conj[j] - i - 1
            if h % t == 0:
                cnt += 1
    return cnt


def tcore_counts(t, N):
    """Coefficients of prod (1-q^{tk})^t / (1-q^k) up to q^N."""
    f = [0] * (N + 1)
    f[0] = 1
    for k in range(1, N + 1):  # divide by (1-q^k)
        for m in range(k, N + 1):
            f[m] += f[m - k]
    for k in range(1, N // t + 1):  # multiply by (1-q^{tk})^t
        for _ in range(t):
            for m in range(N, t * k - 1, -1):
                f[m] -= f[m - t * k]
    return f


def build_cores():
    exe = os.path.join(HERE, "cores")
    src = os.path.join(HERE, "cores.c")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.check_call(["cc", "-O2", "-o", exe, src, "-lm"])
    return exe


def load_cores(t, n, check=True):
    """Cores with size <= n, size = n mod t.  Returns (sizes, C) and checks counts vs generating function."""
    exe = build_cores()
    out = os.path.join(HERE, f"cores_t{t}_n{n}.txt")
    hist = os.path.join(HERE, f"cores_hist_t{t}_n{n}.txt")
    if not os.path.exists(out):
        with open(out, "w") as fh:
            subprocess.check_call([exe, str(t), str(n), hist], stdout=fh)
    data = np.loadtxt(out, dtype=np.int64, ndmin=2)
    if check:
        h = [int(line.split()[1]) for line in open(hist)]
        g = tcore_counts(t, n)
        assert h == g, f"core counts differ from generating function t={t} n={n}"
    return data[:, 0], data[:, 1:]


def multisets(t):
    return list(itertools.combinations_with_replacement(range(t), t))


def gr_mul(u, v, t):
    """Multiply in Z[Z_t] (vectors of length t, int / object)."""
    w = [0] * t
    for i in range(t):
        if u[i]:
            for j in range(t):
                w[(i + j) % t] += u[i] * v[j]
    return w


def W_dist(b, t, J, p):
    """W_b(j) for j<=J as group-ring vectors: [y^j] prod_k P(x^{b_k} y)."""
    series = [[0] * t for _ in range(J + 1)]
    series[0][0] = 1
    for bk in b:
        new = [[0] * t for _ in range(J + 1)]
        for j in range(J + 1):
            for mm in range(J + 1 - j):
                coef = p[mm]
                r = (bk * mm) % t
                for s in range(t):
                    if series[j][s]:
                        new[j + mm][(s + r) % t] += series[j][s] * coef
        series = new
    return series


def T_dist(a, sizes, C, t, n):
    """T_a(j) as group-ring vectors: T[j][r] = #cores of size n-tj with a.c = r mod t."""
    J = n // t
    ac = (C @ np.asarray(a, dtype=np.int64)) % t
    jj = (n - sizes) // t
    T = np.zeros((J + 1, t), dtype=np.int64)
    np.add.at(T, (jj, ac), 1)
    return T


def V_dist(T, W, t):
    J = len(W) - 1
    V = [0] * t
    for j in range(J + 1):
        Tj = [int(x) for x in T[j]]
        prod = gr_mul(Tj, W[j], t)
        for r in range(t):
            V[r] += prod[r]
    return V


def primes_1_mod(mod, start, count):
    res = []
    q = start - (start % mod) + 1
    while len(res) < count:
        if q > 2 and all(q % d for d in range(2, int(q ** 0.5) + 1)):
            res.append(q)
        q += mod
    return res


def root_of_unity(P, t):
    for g in range(2, P):
        w = pow(g, (P - 1) // t, P)
        if w != 1:
            return w
    raise ValueError
