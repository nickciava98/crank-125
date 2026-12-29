# Row 2 (family GKS-lin), level 125, fast version of k11: the 9-dimensional DFT is V = F4 . W . F5^T with
# Kronecker DFT matrices (BLAS).  Float64 is exact modulo P < 2^20 (products < 2^40, sums of <= 3125 terms < 2^52).
# Two primes P1, P2 = 1 mod 125 below 2^20; a lift survives only if V = 0 modulo both; survivors are then checked
# exactly in Z[omega_125].  Same jobs (pairs up to units) as k11_level125.py.
import os, sys, pickle, time, numpy as np
from functools import reduce
from k04_gks import Exact, is_zero, isprime
def primes20(k):
    out = []; p = (2**20)//125*125 + 1
    while len(out) < k:
        p -= 125
        if isprime(p): out.append(p)
    return out
def root125(P):
    for h in range(2, 10**6):
        g = pow(h, (P-1)//125, P)
        if pow(g, 25, P) != 1: return g
def jobs_of(n):
    S = pickle.load(open(f"cache/k06_{n}_25.pkl", "rb"))
    S = [(tuple(int(v) for v in a), tuple(int(v) for v in b)) for a, b in S]
    A = sorted({a for a, _ in S}); units = [u for u in range(25) if u % 5]; stab = [1, 6, 11, 16, 21]
    assert all(x % 5 == 0 for a in A for x in a)
    reps = sorted({min(tuple((u*x) % 25 for x in a) for u in units) for a in A})
    jobs = []
    for a0 in reps:
        Ba = {b for a, b in S if a == a0}
        for u in units:
            ua = tuple((u*x) % 25 for x in a0)
            assert {b for a, b in S if a == ua} == {tuple(sorted((u*x) % 25 for x in b)) for b in Ba}
        orb = set()
        for b in sorted(Ba):
            if b in orb: continue
            jobs.append((a0, b)); orb |= {tuple(sorted((u*x) % 25 for x in b)) for u in stab}
    return S, reps, jobs
class Ctx:
    def __init__(self, ex, P):
        self.P = P; g = root125(P); self.gp = np.array([pow(g, e, P) for e in range(125)], dtype=np.float64)
        z = pow(g, 25, P); F1 = np.array([[pow(z, (u*x) % 5, P) for x in range(5)] for u in range(5)], dtype=np.float64)
        def kron(k):
            M = np.array([[1.0]])
            for _ in range(k): M = np.fmod(np.kron(M, F1), P)
            return M
        self.F4, self.F5 = kron(4), kron(5)
        self.ex = ex; self.U = {}
        self.cs = np.array([c for c, _ in ex.C], dtype=np.int64)
        self.cj = np.array([(ex.n - sz)//5 for _, sz in ex.C])
        self.cy = (self.cs[:, 1:] % 5) @ np.array([125, 25, 5, 1])
        self.p = np.array([x % P for x in ex.p], dtype=np.float64)
    def Umat(self, a0):
        if a0 not in self.U:
            J = self.ex.J; U = np.zeros((J+1, 625))
            vals = self.gp[(self.cs @ np.array(a0)) % 125]
            np.add.at(U, (self.cj, self.cy), vals)
            self.U[a0] = np.fmod(U, self.P)
        return self.U[a0]
    def V(self, a0, b):
        P = self.P; J = self.ex.J; m = np.arange(J+1)
        R = np.zeros((J+1, 1)); R[0, 0] = 1
        for i in range(5):
            vals = np.fmod(self.p * self.gp[(b[i]*m) % 125], P)
            new = np.zeros((J+1, R.shape[1], 5))
            for mm in range(J+1):
                new[mm:, :, mm % 5] += R[:J+1-mm] * vals[mm]
            R = np.fmod(new, P).reshape(J+1, -1)
        W = np.fmod(self.Umat(a0).T @ R, P)                    # (625, 3125)
        W = np.fmod(self.F4 @ W, P)
        return np.fmod(W @ self.F5.T, P)
def main(n, part, parts):
    ex = Exact(n); S, reps, jobs = jobs_of(n)
    jobs = jobs[part::parts]
    P1, P2 = primes20(2); C1, C2 = Ctx(ex, P1), Ctx(ex, P2)
    t0 = time.time(); cand = 0; exact = []
    for k, (a0, b) in enumerate(jobs):
        Z = C1.V(a0, b) == 0
        if Z.any():
            Z &= C2.V(a0, b) == 0
            for ya, xb in zip(*np.nonzero(Z)):
                cand += 1
                aa = [(ya // 125) % 5, (ya // 25) % 5, (ya // 5) % 5, ya % 5]
                bb = [(xb // 5**(4-i)) % 5 for i in range(5)]
                a2 = (0,) + tuple((a0[i+1] + 25*aa[i]) % 125 for i in range(4))
                b2 = tuple((b[i] + 25*bb[i]) % 125 for i in range(5))
                if is_zero(ex.V(a2, b2, 125), 125): exact.append((a2, b2))
        if k % 200 == 0: print(f"  part {part}: {k}/{len(jobs)}  cand {cand} exact {len(exact)} [{time.time()-t0:.0f}s]", flush=True)
    print(f"n={n} part {part}/{parts}: {len(jobs)} pairs x 5^9 lifts; zero mod P1 and P2: {cand}; exact zeros V_125: {len(exact)}", flush=True)
    pickle.dump(exact, open(f"cache/k11b_{n}_{part}_{parts}.pkl", "wb"))
if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
