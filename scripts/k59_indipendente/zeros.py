"""Find all (a, b multiset) with V(a,b) = 0: filter in two primes F_P, P = 1 mod t, then exact check
(class counts of s all equal, via exact T_a(j) and W_b(j) in Z[Z_t])."""
import itertools
import time

import numpy as np

from common import (T_dist, V_dist, W_dist, load_cores, multisets, partition_numbers,
                    primes_1_mod, root_of_unity)


def series_hat(t, J, p, P, w):
    """S[v][m] = p(m) * w^{v m} mod P."""
    S = np.zeros((t, J + 1), dtype=np.int64)
    for v in range(t):
        for m in range(J + 1):
            S[v, m] = (p[m] % P) * pow(w, v * m, P) % P
    return S


def W_hat_all(B, t, J, p, P, w):
    S = series_hat(t, J, p, P, w)
    M = len(B)
    cur = np.zeros((M, J + 1), dtype=np.int64)
    cur[:, 0] = 1
    for k in range(t):
        Sk = S[B[:, k]]  # M x (J+1)
        new = np.zeros_like(cur)
        for j in range(J + 1):
            acc = np.zeros(M, dtype=np.int64)
            for i in range(j + 1):
                acc = (acc + cur[:, i] * Sk[:, j - i]) % P
            new[:, j] = acc
        cur = new
    return cur


def T_dist_batch(A, sizes, C, t, n):
    J = n // t
    jj = (n - sizes) // t
    ac = (A @ C.T) % t
    idx = jj[None, :] * t + ac + (np.arange(len(A)) * (J + 1) * t)[:, None]
    cnt = np.bincount(idx.ravel(), minlength=len(A) * (J + 1) * t)
    return cnt.reshape(len(A), J + 1, t)


class ZeroFinder:
    def __init__(self, t, n, nprimes=2):
        self.t, self.n = t, n
        self.J = n // t
        self.p = partition_numbers(n)
        self.sizes, self.C = load_cores(t, n)
        self.B = np.array(multisets(t), dtype=np.int64)
        self.primes = primes_1_mod(t, 1 << 27, nprimes)
        self.roots = [root_of_unity(P, t) for P in self.primes]
        self.What = [W_hat_all(self.B, t, self.J, self.p, P, w) for P, w in zip(self.primes, self.roots)]
        self.wpow = [np.array([pow(w, r, P) for r in range(t)], dtype=np.int64)
                     for P, w in zip(self.primes, self.roots)]
        self.Wcache = {}

    def W_exact(self, b):
        b = tuple(b)
        if b not in self.Wcache:
            self.Wcache[b] = W_dist(b, self.t, self.J, self.p)
        return self.Wcache[b]

    def find(self, A, chunk=200):
        """Return list of (a tuple, b tuple, exact V distribution) with V = 0; plus #modular candidates."""
        t = self.t
        zeros = []
        cand_total = 0
        for s0 in range(0, len(A), chunk):
            Ac = np.asarray(A[s0:s0 + chunk], dtype=np.int64)
            Td = T_dist_batch(Ac, self.sizes, self.C, t, self.n)
            mask = None
            for P, wp, Wh in zip(self.primes, self.wpow, self.What):
                Th = (Td % P) @ wp % P  # chunk x (J+1)
                Vh = (Th @ Wh.T) % P
                z = Vh == 0
                mask = z if mask is None else (mask & z)
            ia, ib = np.nonzero(mask)
            cand_total += len(ia)
            for x, y in zip(ia, ib):
                V = V_dist(Td[x], self.W_exact(self.B[y]), t)
                assert sum(V) == self.p[self.n]
                if len(set(V)) == 1:
                    zeros.append((tuple(int(v) for v in Ac[x]), tuple(int(v) for v in self.B[y]), V))
        return zeros, cand_total


def all_forms(t):
    return np.array([(0,) + a for a in itertools.product(range(t), repeat=t - 1)], dtype=np.int64)


if __name__ == "__main__":
    import sys
    for t, n, expected in [(5, 124, 2860), (7, 96, 79548)]:
        t0 = time.time()
        zf = ZeroFinder(t, n)
        A = all_forms(t)
        zeros, cand = zf.find(A, chunk=2000)
        print(f"t={t} n={n}: forms={len(A)} multisets={len(zf.B)} cores={len(zf.C)} primes={zf.primes} "
              f"modular candidates={cand} exact zeros={len(zeros)} expected={expected} "
              f"{'CONFERMA' if len(zeros) == expected else 'DISACCORDO'} time={time.time() - t0:.1f}s",
              flush=True)
