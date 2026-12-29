import sys, subprocess, random, re, itertools
import numpy as np

D = sys.argv[0].rsplit('/', 1)[0]
NUC = D + '/nuclei'
PRIMES = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563, 2147483549, 2147483543]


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


def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0:
        yield (); return
    for k in range(min(n, mx), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def abacus(lam, t):
    B = t * max(1, -(-len(lam) // t))
    beta = [(lam[i] if i < len(lam) else 0) + B - (i + 1) for i in range(B)]
    c, m, corebeta = [], [], []
    for r in range(t):
        pos = sorted([b // t for b in beta if b % t == r], reverse=True)
        k = len(pos)
        c.append(k - B // t)
        m.append(sum(pos[j] - (k - 1 - j) for j in range(k)))
        corebeta += [t * q + r for q in range(k)]
    corebeta.sort(reverse=True)
    core = tuple(x for x in (corebeta[i] - (B - 1 - i) for i in range(B)) if x > 0)
    return c, m, core


def hooks(lam):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    return [lam[i] - j + conj[j] - i - 1 for i in range(len(lam)) for j in range(lam[i])]


def direct(n, t, rows):
    """rows: list of (a0, alpha, b0, beta) full length t. returns N, L, Q per row"""
    M = t * t
    out = [([0] * M, [0] * t, [0] * t) for _ in rows]
    for lam in partitions(n):
        c, m, core = abacus(lam, t)
        assert sum(c) == 0
        ks = (t * sum(x * x for x in c)) // 2 + sum(r * c[r] for r in range(t))
        assert ks == sum(core) and sum(lam) == ks + t * sum(m)
        assert all(h % t for h in hooks(core))
        for (a0, al, b0, be), (N, L, Q) in zip(rows, out):
            s0 = sum(x * y for x, y in zip(a0, c)) + sum(x * y for x, y in zip(b0, m))
            sp = sum(x * y for x, y in zip(al, c)) + sum(x * y for x, y in zip(be, m))
            s = (s0 + t * sp) % M
            N[s] += 1
            v = s0 % t; e = (s0 % M) // t
            L[v] = (L[v] + (e + sp) % t) % t
            Q[v] = (Q[v] + ((e + sp) % t) ** 2) % t
    return out


def core_tables(n, t, avecs):
    inp = f"{t} {n} {len(avecs)}\n" + "\n".join(" ".join(str(x) for x in a) for a in avecs) + "\n"
    r = subprocess.run([NUC], input=inp, capture_output=True, text=True, check=True)
    sys.stderr.write(r.stderr)
    M, J = t * t, n // t
    arr = np.array([int(x) for x in r.stdout.split()], dtype=np.int64)
    return arr.reshape(len(avecs), J + 1, M)


def quotient_table(J, t, b, P, pn):
    M = t * t
    F = np.zeros((J + 1, M), dtype=np.int64); F[0, 0] = 1
    for br in b:
        G = np.zeros_like(F)
        for m in range(J + 1):
            pm = pn[m] % P
            G[m:] = (G[m:] + pm * np.roll(F[:J + 1 - m], (br * m) % M, axis=1)) % P
        F = G
    return F


def counts(n, t, A, b, pn):
    """A: (J+1, M) core table for this row; returns exact N_w list via CRT"""
    M, J = t * t, n // t
    res = []
    for P in PRIMES:
        Bt = quotient_table(J, t, b, P, pn)
        Am = A % P
        N = np.zeros(M, dtype=np.int64)
        for r in range(M):
            N = (N + ((Am[:, r:r + 1] * np.roll(Bt, r, axis=1)) % P).sum(axis=0)) % P
        res.append([int(x) for x in N])
    out = []
    Mod = 1
    for P in PRIMES: Mod *= P
    for w in range(M):
        x = 0
        for P, Nl in zip(PRIMES, res):
            Mi = Mod // P
            x += Nl[w] * Mi * pow(Mi, -1, P)
        out.append(x % Mod)
    return out


def LQ(N, t):
    L = [sum(u * N[v + t * u] for u in range(t)) % t for v in range(t)]
    Q = [sum(u * u * N[v + t * u] for u in range(t)) % t for v in range(t)]
    return L, Q


def full(t, a0, al, b0, be):
    M = t * t
    a = [(x + t * y) % M for x, y in zip(a0, al)]
    b = [(x + t * y) % M for x, y in zip(b0, be)]
    return a, b
