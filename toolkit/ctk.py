"""Crank toolkit (giro 125, 13/12/2026): partitions, t-cores, t-quotients, residue vectors, known cranks,
exact distributions (enumeration and generating functions), Fourier criterion."""
from collections import Counter
from functools import lru_cache
import itertools
import sys

sys.setrecursionlimit(100000)


# ---------------------------------------------------------------- partitions
def parts(n, m=None):
    """All partitions of n (non-increasing tuples), parts <= m."""
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def pvec(N):
    """p(0..N) exactly (Euler pentagonal recurrence)."""
    p = [0] * (N + 1)
    p[0] = 1
    for n in range(1, N + 1):
        s, k = 0, 1
        while True:
            g1 = k * (3 * k - 1) // 2
            if g1 > n:
                break
            sg = 1 if k % 2 else -1
            s += sg * p[n - g1]
            g2 = k * (3 * k + 1) // 2
            if g2 <= n:
                s += sg * p[n - g2]
            k += 1
        p[n] = s
    return p


# ---------------------------------------------------------------- residues, abacus, cores, quotients
def rvec(lam, t):
    """r_k = number of cells (i, j) (1-based) with j - i = k mod t (GKS §4)."""
    r = [0] * t
    for i, p in enumerate(lam, 1):
        for j in range(1, p + 1):
            r[(j - i) % t] += 1
    return r


def abacus(lam, t):
    """Abacus with B = t*ceil(len/t) beads (B = t if empty): charges c_r and quotient components Q_r."""
    B = len(lam) + (-len(lam)) % t
    if B == 0:
        B = t
    L = list(lam) + [0] * (B - len(lam))
    beta = [L[i] + (B - 1 - i) for i in range(B)]
    run = [sorted([b // t for b in beta if b % t == r], reverse=True) for r in range(t)]
    c = [len(x) - B // t for x in run]
    quo = [tuple(x for x in (lv - (len(run[r]) - 1 - j) for j, lv in enumerate(run[r])) if x > 0) for r in range(t)]
    return c, quo


def from_abacus(c, quo, t):
    """Inverse of abacus (up to the bead count)."""
    base = max(0, -min(c)) + max([len(q) for q in quo] + [0]) + 1
    beta = []
    for r in range(t):
        k = base + c[r]
        q = list(quo[r]) + [0] * (k - len(quo[r]))
        beta += [t * (q[j] + (k - 1 - j)) + r for j in range(k)]
    beta.sort(reverse=True)
    m = len(beta)
    lam = [beta[i] - (m - 1 - i) for i in range(m)]
    return tuple(x for x in lam if x > 0)


def core(lam, t):
    c, quo = abacus(lam, t)
    return from_abacus(c, [()] * t, t)


def quotient_sizes(lam, t):
    return [sum(q) for q in abacus(lam, t)[1]]


def cores_upto(t, N):
    """All t-cores of size <= N as (size, charges), sum of charges 0, |core| = (t/2)|c|^2 + sum i c_i
    (checked against the partitions in the tests). Recursive enumeration with a lower bound for pruning."""
    def term(i, x):
        return t * x * x / 2 + i * x
    R = 1
    while t * R * R / 2 - (t - 1) * R <= N + 1:
        R += 1
    mins = [min(term(i, x) for x in range(-R, R + 1)) for i in range(t)]
    tail = [0.0] * (t + 1)
    for i in range(t - 1, -1, -1):
        tail[i] = tail[i + 1] + mins[i]
    out = []
    c = [0] * t

    def rec(i, part, tot):
        if i == t - 1:
            x = -tot
            c[i] = x
            size = part + term(i, x)
            if size <= N + 1e-9:
                out.append((int(round(size)), tuple(c)))
            return
        for x in range(-R, R + 1):
            v = part + term(i, x)
            if v + tail[i + 1] <= N + 1e-9:
                c[i] = x
                rec(i + 1, v, tot + x)
    rec(0, 0.0, 0)
    return out


@lru_cache(maxsize=None)
def quot_weight_law(t, s):
    """L[w] = sum over t-tuples (m_0..m_{t-1}) with sum m = s and sum i m_i = w (mod t) of prod p(m_i)."""
    p = pvec(s)
    L = [[0] * t for _ in range(s + 1)]
    L[0][0] = 1
    for i in range(t):
        new = [[0] * t for _ in range(s + 1)]
        for a in range(s + 1):
            for w in range(t):
                v = L[a][w]
                if v:
                    for m in range(s - a + 1):
                        new[a + m][(w + i * m) % t] += v * p[m]
        L = new
    return tuple(L[s])


def core_weight_law(n, t, f):
    """Law of F(lam) = f(core, s, w) with s = total quotient size, w = sum i |Q_i| mod t (abacus runners =
    residues of lam_j - j, Garvan's labels). Exact, through Bijection 1."""
    law = Counter()
    for size, c in cores_upto(t, n):
        if (n - size) % t:
            continue
        s = (n - size) // t
        kap = from_abacus(list(c), [()] * t, t)
        for w, cnt in enumerate(quot_weight_law(t, s)):
            if cnt:
                law[f(kap, s, w)] += cnt
    return law


# ---------------------------------------------------------------- statistics
def rank(lam):
    return (lam[0] - len(lam)) if lam else 0


def ag_crank(lam):
    if not lam:
        return 0
    w = lam.count(1)
    return lam[0] if w == 0 else sum(1 for x in lam if x > w) - w


GKS_R = {5: (0, 1, 2, -2, -1), 7: (0, 2, 1, 1, -1, -1, -2), 11: (0, -6, -4, -2, -2, -1, 1, 2, 2, 4, 6)}


def gks_crank(lam, t):
    """GKS 1990, Proposition 1: linear form in the r-vector (mod t)."""
    r = rvec(lam, t)
    return sum(a * x for a, x in zip(GKS_R[t], r)) % t


def garvan_s(r):
    t = len(r)
    return r[0] - sum(r[i] ** 2 - r[i] * r[(i + 1) % t] for i in range(t))


def garvan_quotient(lam, t):
    """Garvan 2001, proof of Lemma 2.1: t dummy zeros, sequence lam_j - j, runners by residue i;
    |lam^_i| = sum_k k * n_{i,k}, n_{i,k} = [mu_{i,k}/t] - [mu_{i,k+1}/t] - 1."""
    m = len(lam)
    seq = [lam[j - 1] - j for j in range(1, m + 1)] + [-m - k for k in range(1, t + 1)]
    sizes = []
    for i in range(t):
        mu = [x for x in seq if x % t == i]
        sizes.append(sum(k * (mu[k - 1] // t - mu[k] // t - 1) for k in range(1, len(mu))))
    return sizes


def garvan_c3(lam, t):
    """Garvan 2001 (3.7), read through the proof of Lemma 2.1:
    c3 = sum_j (lam_j - j)[(lam_j - j)/t] - sum_i i (d_i(d_i+1)/2 + d_i [mu_{i,k_i}/t]) mod t,
    mu_{i,k_i} the dummy term -m-1..-m-t congruent to i."""
    m = len(lam)
    seq = [lam[j - 1] - j for j in range(1, m + 1)]
    d = [0] * t
    for x in seq:
        d[x % t] += 1
    dummy = {(-m - k) % t: (-m - k) // t for k in range(1, t + 1)}
    s = sum(x * (x // t) for x in seq)
    s -= sum(i * (d[i] * (d[i] + 1) // 2 + d[i] * dummy[i]) for i in range(1, t))
    return s % t


def garvan25(lam):
    """Garvan 2001, Theorem 3.4 (partitions of 25n+24), value in Z5 x Z5."""
    r = rvec(lam, 5)
    c1 = (2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5
    if garvan_s(r) % 5 == 0:
        return (c1, (r[2] - r[3]) % 5)
    return (c1, garvan_c3(lam, 5))


def garvan49(lam):
    """Garvan 2001, Corollary 3.1 (partitions of 49n+47), value in Z7 x Z7."""
    r = rvec(lam, 7)
    c1 = (5 * r[1] - r[2] - r[3] + r[4] + r[5] - 5 * r[6]) % 7
    if garvan_s(r) % 7 == 0:
        return (c1, (r[3] + 4 * r[4] - 4 * r[5] - r[6]) % 7)
    return (c1, garvan_c3(lam, 7))


# ---------------------------------------------------------------- distributions
def dist_enum(n, stat):
    """Exact law of stat on the partitions of n, by enumeration."""
    return Counter(stat(lam) for lam in parts(n))


def is_equi(cnt, M):
    """cnt: Counter over the M classes; equal sizes?"""
    vals = [cnt.get(k, 0) for k in range(M)] if not isinstance(next(iter(cnt)), tuple) else list(cnt.values())
    return len(vals) == M and len(set(vals)) == 1


def dyson_rank_law(n, M):
    """N(m, n) summed by m mod M, from the Atkin–Swinnerton-Dyer / Dyson generating function
    sum_n N(m,n) q^n = (1/(q)_inf) sum_{k>=1} (-1)^{k-1} q^{k(3k-1)/2 + |m| k} (1 - q^k)  (n >= 1)."""
    p = pvec(n)
    out = [0] * M
    for m in range(-n, n + 1):
        s, k = 0, 1
        while k * (3 * k - 1) // 2 + abs(m) * k <= n:
            e = k * (3 * k - 1) // 2 + abs(m) * k
            sg = 1 if k % 2 else -1
            s += sg * (p[n - e] - (p[n - e - k] if n - e - k >= 0 else 0))
            k += 1
        out[m % M] += s
    return out


def ag_crank_law(n, M):
    """M(m, n) by m mod M: sum_n M(m,n) q^n = (1/(q)_inf) sum_{k>=1} (-1)^{k-1} q^{k(k-1)/2 + |m| k}(1 - q^k), n > 1."""
    p = pvec(n)
    out = [0] * M
    for m in range(-n, n + 1):
        s, k = 0, 1
        while k * (k - 1) // 2 + abs(m) * k <= n:
            e = k * (k - 1) // 2 + abs(m) * k
            sg = 1 if k % 2 else -1
            s += sg * (p[n - e] - (p[n - e - k] if n - e - k >= 0 else 0))
            k += 1
        out[m % M] += s
    return out


@lru_cache(maxsize=None)
def tuple_counts(t, N):
    """W[s] = number of t-tuples of partitions with total size s (coefficients of P(q)^t), s <= N."""
    p = pvec(N)
    W = [1] + [0] * N
    for _ in range(t):
        W = [sum(W[i] * p[s - i] for i in range(s + 1)) for s in range(N + 1)]
    return tuple(W)


def core_quotient_law(n, t, f_core, g_quot=None):
    """Law of a statistic F(lam) = f_core(core) if g_quot is None, else g_quot(core, m) with m = quotient sizes.
    Uses Bijection 1: partitions of n <-> (t-core of size n - t s, t-tuple of partitions of total s).
    With g_quot, sums over all size vectors m (weights prod p(m_i))."""
    law = Counter()
    p = pvec(n)
    cs = cores_upto(t, n)
    for size, c in cs:
        if (n - size) % t:
            continue
        s = (n - size) // t
        kap = from_abacus(list(c), [()] * t, t)
        if g_quot is None:
            law[f_core(kap)] += tuple_counts(t, s)[s]
        else:
            for m in compositions(s, t):
                w = 1
                for x in m:
                    w *= p[x]
                law[g_quot(kap, m)] += w
    return law


def compositions(s, k):
    if k == 1:
        yield (s,)
        return
    for a in range(s + 1):
        for rest in compositions(s - a, k - 1):
            yield (a,) + rest
