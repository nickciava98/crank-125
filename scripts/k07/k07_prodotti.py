# Row 5: Dyson-type products F_e(z,q) = prod_{k>=1} prod_{j=-J..J} (1 - z^j q^k)^(-e_j), sum_j e_j = 1
# (so F_e(1,q) = 1/(q;q)_inf; Dyson's crank is e_0=-1, e_1=e_-1=1).  The "statistic" of F_e is equidistributed
# mod 125 on n iff [q^n] F_e(zeta^d, q) = 0 for d = 1, 5, 25 (zeta primitive 125th root; Galois conjugates follow).
# Screening modulo primes P = 1 mod 125 (vectorised over e), exact confirmation in Z[x]/Phi_125 for candidates.
import sys, itertools, numpy as np
def isprime(x):
    i = 2
    while i*i <= x:
        if x % i == 0: return False
        i += 1
    return x > 1
def primes(k):
    out = []; p = (2**31)//125*125 + 1
    while len(out) < k:
        p -= 125
        if isprime(p): out.append(p)
    return out
def root(P):
    for h in range(2, 10**6):
        g = pow(h, (P-1)//125, P)
        if pow(g, 25, P) != 1: return g
def mulmod(a, b, P):   # elementwise a*b mod P for int64 arrays with values < 2^31
    return ((a * (b >> 16) % P) * 65536 + a * (b & 0xFFFF)) % P
def logseries(y, N, P):
    """log 1/(y q; q)_inf = sum_{k,m} y^m q^{km}/m  -> coefficients g_n (n=0..N) mod P."""
    g = [0]*(N+1)
    for m in range(1, N+1):
        ym = pow(y, m, P) * pow(m, P-2, P) % P
        for k in range(1, N//m + 1): g[k*m] = (g[k*m] + ym) % P
    return np.array(g, dtype=np.int64)
def coeff_batch(E, js, d, N, P, g):
    """E: (B, len(js)) exponents. Returns [q^N] F_e(g^d, q) mod P for each row."""
    L = np.stack([logseries(pow(g, (j*d) % 125, P), N, P) for j in js])     # (nj, N+1)
    Ls = np.zeros((E.shape[0], N+1), dtype=np.int64)
    for c in range(len(js)):
        Ls = (Ls + (E[:, c:c+1] % P) * L[c][None, :]) % P
    # exp: f_0 = 1, n f_n = sum_{k=1}^n k g_k f_{n-k}
    kg = (np.arange(N+1)[None, :] * Ls) % P
    f = np.zeros_like(Ls); f[:, 0] = 1
    for n in range(1, N+1):
        s = np.zeros(E.shape[0], dtype=np.int64)
        for k in range(1, n+1):
            s = (s + mulmod(kg[:, k], f[:, n-k], P)) % P
        f[:, n] = mulmod(s, np.full_like(s, pow(n, P-2, P)), P)
    return f[:, N]
def exact_coeffs(e, js, N):
    """Exact distribution: coefficients of [q^N] F_e(z,q) as Laurent polynomial in z reduced mod z^125 - 1."""
    M = 125
    F = [[0]*M for _ in range(N+1)]; F[0][0] = 1
    for j, ej in zip(js, e):
        for _ in range(abs(ej)):
            for k in range(1, N+1):
                if ej > 0:   # divide by (1 - z^j q^k): F_n += z^j F_{n-k}, increasing n
                    for n in range(k, N+1):
                        src = F[n-k]
                        dst = F[n]
                        for r in range(M):
                            if src[r]: dst[(r+j) % M] += src[r]
                else:        # multiply by (1 - z^j q^k): decreasing n
                    for n in range(N, k-1, -1):
                        src = F[n-k]; dst = F[n]
                        for r in range(M):
                            if src[r]: dst[(r+j) % M] -= src[r]
    return F[N]
def equi(v, M):
    k = M//5
    return all(len({v[r0 + k*i] for i in range(5)}) == 1 for r0 in range(k))
if __name__ == "__main__":
    N = int(sys.argv[1]); J = int(sys.argv[2]); Emax = int(sys.argv[3])
    js = list(range(-J, J+1))
    Es = np.array([e for e in itertools.product(range(-Emax, Emax+1), repeat=len(js)) if sum(e) == 1], dtype=np.int64)
    # z -> z^{-1} symmetry is kept (both e and its mirror are tested)
    print(f"N={N} J={J} |e|<={Emax}: {len(Es)} products", flush=True)
    cand = np.ones(len(Es), dtype=bool)
    for P in primes(2):
        g = root(P)
        for d in (25, 5, 1):
            idx = np.nonzero(cand)[0]
            if len(idx) == 0: break
            c = coeff_batch(Es[idx], js, d, N, P, g)
            cand[idx[c != 0]] = False
            print(f"  P={P} d={d}: {cand.sum()} candidates left", flush=True)
    survivors = []
    for i in np.nonzero(cand)[0]:
        v = exact_coeffs(list(Es[i]), js, N)
        lev = [M for M in (5, 25, 125) if equi([sum(v[r] for r in range(M2, 125, M)) if False else 0 for M2 in range(M)], M)]
        h5 = [sum(v[r::5]) for r in range(5)]; h25 = [sum(v[r::25]) for r in range(25)]
        if len(set(h5)) == 1 and len(set(h25)) == 1 and len(set(v)) == 1: survivors.append(tuple(Es[i]))
    print(f"exact survivors (equidistributed mod 125 at N={N}): {len(survivors)}", survivors[:10])
