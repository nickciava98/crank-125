"""Shared parameters and evaluators for the level-t^2 tests of Theorem G (exact_check, pair_exact2, third_prime,
test_galois).  V(a, b) = sum_j T_a[j] P_b[j] in F_P at a primitive t^2-th root g, P = 1 mod t^3, P < 2^21."""
import os, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CORES_T = os.path.join(HERE, "..", "k32", "cores_t")


def isprime(p):
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


class Params:
    def __init__(self, t, n, nprimes=3):
        self.t, self.n = t, n
        self.J, self.T2, self.T3, self.NB = n // t, t * t, t ** 3, t ** (t - 1)
        self.PRIMES = []
        P = (2 ** 21) // self.T3 * self.T3 + 1
        while len(self.PRIMES) < nprimes:
            if isprime(P): self.PRIMES.append(P)
            P -= self.T3

    def setup(self, P):
        """(g, partition numbers mod P): g a primitive t^2-th root of unity in F_P."""
        t, T2, J = self.t, self.T2, self.J
        g = next(pow(h, (P - 1) // T2, P) for h in range(2, 1000) if pow(pow(h, (P - 1) // T2, P), t, P) != 1)
        pm = [1] + [0] * J
        for k in range(1, J + 1):
            for i in range(k, J + 1): pm[i] += pm[i - k]
        return g, np.array([x % P for x in pm], dtype=np.int64)

    def alpha_index(self, al):
        """alpha = (alpha_1..alpha_{t-1}) -> row of H (base t, alpha_1 least significant, as k32/g3 dft)"""
        u = 0
        for k in reversed(range(self.t - 1)): u = u * self.t + al[k]
        return u

    def alpha_of(self, u):
        out = []
        for k in range(self.t - 1): out.append(u % self.t); u //= self.t
        return tuple(out)

    def _chars(self, a, P, g):
        fn = os.path.join(HERE, f"char_{os.getpid()}.bin")
        subprocess.run([CORES_T, "char", str(self.t), str(self.n), str(self.T2), str(P), str(g),
                        ",".join(map(str, a)), fn], check=True, capture_output=True)
        G = np.fromfile(fn, dtype=np.uint32).astype(np.int64).reshape(self.J + 1, -1); os.remove(fn)
        return G

    def T_of(self, a, P, g):
        """T_a[j] for a = (a_1..a_{t-1}) mod t^2, one pass over the cores."""
        return self._chars(a, P, g).sum(1) % P

    def H_of(self, a0, P, g):
        """rows T_{a0 + t alpha}[j] for every alpha (row alpha_index(alpha)): per-bin characters, then a DFT."""
        t, J = self.t, self.J
        G = self._chars(a0, P, g)
        z = pow(g, t, P)
        W = np.array([[pow(z, (x * y) % t, P) for y in range(t)] for x in range(t)], dtype=np.int64)
        Hh = G.reshape((J + 1,) + (t,) * (t - 1)) % P
        for ax in range(1, t):
            Hh = np.moveaxis(np.tensordot(Hh, W, axes=([ax], [1])) % P, -1, ax)
        return Hh.reshape(J + 1, self.NB).T.copy()

    def P_of(self, b, P, g, pm, cache):
        """P_b[j] = [y^j] prod_i P(g^(b_i) y) mod P."""
        J, T2 = self.J, self.T2
        acc = np.zeros(J + 1, dtype=np.int64); acc[0] = 1
        for x in b:
            if x not in cache:
                cache[x] = pm * np.array([pow(g, (x * m) % T2, P) for m in range(J + 1)], dtype=np.int64) % P
            acc = np.convolve(acc, cache[x])[:J + 1] % P
        return acc
