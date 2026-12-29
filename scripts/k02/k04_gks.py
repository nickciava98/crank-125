# Row 2: statistics linear in the 5-core charges c and the 5-quotient sizes m_r = |Q_r|:
#   s(lambda) = a.c + b.m  (mod M),  a in (Z/M)^5 / <(1,..,1)>,  b in (Z/M)^5.
# The joint law is exact from generating functions: |lambda| = |c| + 5 sum m_r, |c| = 5/2 |c|^2 + sum r c_r,
# weight prod p(m_r). V_M(a,b) = sum_lambda omega_M^{s} = sum_j T_a[j] P_b[j].
import numpy as np, itertools, sys
def pvec(N):
    p = [1] + [0]*N
    for k in range(1, N+1):
        for i in range(k, N+1): p[i] += p[i-k]
    return p
def cores(n):
    out = []
    R = 12
    for c1 in range(-R, R+1):
        for c2 in range(-R, R+1):
            for c3 in range(-R, R+1):
                for c4 in range(-R, R+1):
                    c0 = -(c1+c2+c3+c4); c = (c0, c1, c2, c3, c4)
                    sz = (5*sum(x*x for x in c) + 2*sum(r*x for r, x in enumerate(c)))//2
                    if sz <= n and (n - sz) % 5 == 0: out.append((c, sz))
    return out
class Exact:
    """Exact values in Z[omega_M] as integer coefficient vectors of length M (redundant basis)."""
    def __init__(self, n):
        self.n = n; self.J = n//5; self.p = pvec(self.J); self.C = cores(n)
    def T(self, a, M):
        T = [[0]*M for _ in range(self.J+1)]
        for c, sz in self.C:
            T[(self.n - sz)//5][sum(x*y for x, y in zip(a, c)) % M] += 1
        return T
    def Pb(self, b, M):
        P = [[0]*M for _ in range(self.J+1)]; P[0][0] = 1
        for br in b:
            Q = [[0]*M for _ in range(self.J+1)]
            for j in range(self.J+1):
                for r in range(M):
                    v = P[j][r]
                    if not v: continue
                    for m in range(self.J+1-j):
                        Q[j+m][(r + br*m) % M] += v*self.p[m]
            P = Q
        return P
    def V(self, a, b, M):
        T, P = self.T(a, M), self.Pb(b, M); out = [0]*M
        for j in range(self.J+1):
            for r, x in enumerate(T[j]):
                if x:
                    for t, y in enumerate(P[j]):
                        if y: out[(r+t) % M] += x*y
        return out
    def hist(self, a, b, M):
        return self.V(a, b, M)   # coefficient r = number of lambda with s = r mod M
def is_zero(v, M):
    k = M//5
    return all(len({v[r0 + k*i] for i in range(5)}) == 1 for r0 in range(k))
# --- modular (NTT) evaluation for screening: omega -> g in F_P, P = 1 mod 125
PR = [1073740501, 1073736751]   # primes = 1 mod 125
def isprime(x):
    if x < 2: return False
    i = 2
    while i*i <= x:
        if x % i == 0: return False
        i += 1
    return True
def root125(P):
    for h in range(2, 1000):
        g = pow(h, (P-1)//125, P)
        if pow(g, 25, P) != 1: return g
class Mod:
    def __init__(self, ex, P):
        assert isprime(P) and P % 125 == 1
        self.ex, self.P = ex, P; self.g = root125(P)
        self.cs = np.array([c for c, _ in ex.C], dtype=np.int64)
        self.cj = np.array([(ex.n - sz)//5 for _, sz in ex.C], dtype=np.int64)
    def gM(self, M): return pow(self.g, 125//M, self.P)
    def Tmat(self, A, M):
        """A: array (k,5) of a's. Returns (k, J+1) matrix of T_a[j] mod P."""
        P = self.P; g = self.gM(M)
        pw = np.array([pow(g, e, P) for e in range(M)], dtype=np.int64)
        E = (A @ self.cs.T) % M                       # (k, #cores)
        G = pw[E]
        out = np.zeros((A.shape[0], self.ex.J+1), dtype=np.int64)
        for j in range(self.ex.J+1):
            sel = self.cj == j
            if sel.any(): out[:, j] = G[:, sel].sum(axis=1) % P
        return out
    def Pmat(self, B, M):
        """B: array (k,5). Returns (k, J+1) of P_b[j] mod P."""
        P = self.P; g = self.gM(M); J = self.ex.J; p = np.array(self.ex.p, dtype=np.int64) % P
        pw = np.array([pow(g, e, P) for e in range(M)], dtype=np.int64)
        m = np.arange(J+1)
        out = np.zeros((B.shape[0], J+1), dtype=np.int64); out[:, 0] = 1
        for r in range(5):
            f = (p[None, :] * pw[(B[:, r:r+1] * m[None, :]) % M]) % P     # (k, J+1)
            new = np.zeros_like(out)
            for j in range(J+1):
                new[:, j:] = (new[:, j:] + out[:, j:j+1] * f[:, :J+1-j]) % P
            out = new
        return out
    def pair(self, TA, PB):
        # (ka, J+1) x (kb, J+1) -> (ka, kb) mod P, avoiding overflow: split PB into 15-bit halves
        P = self.P
        lo = PB & 0x7FFF; hi = PB >> 15
        r1 = np.zeros((TA.shape[0], PB.shape[0]), dtype=np.int64); r2 = np.zeros_like(r1)
        for j in range(TA.shape[1]):
            r1 = (r1 + TA[:, j:j+1] * lo[None, :, j]) % P
            r2 = (r2 + TA[:, j:j+1] * hi[None, :, j]) % P
        return (r1 + (r2 * 32768) % P) % P
