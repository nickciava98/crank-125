# Row 6: the Dyson-type product family of row 5 at the first n of the open progressions for t^a.
# F_e(z,q) = prod_k prod_{|j|<=J} (1 - z^j q^k)^(-e_j), sum e_j = 1.  If the q^N coefficient D(z) were
# equidistributed mod T, then D(g) = 0 for every g with g^T = 1, g != 1 (geometric sum).  We evaluate at roots of
# order L | T (L = t, t^2) modulo primes P = 1 mod L: D(g) != 0 mod P proves D not equidistributed mod T.
import sys, itertools, numpy as np
sys.path.insert(0, "../k07")
from k07_prodotti import isprime, mulmod, coeff_batch as _cb
def prime1(L, below=2**31):
    p = (below - 1)//L*L + 1
    while not isprime(p): p -= L
    return p
def rootL(P, L, t):
    for h in range(2, 10**6):
        g = pow(h, (P-1)//L, P)
        if pow(g, L//t, P) != 1: return g
def logseries(y, N, P):
    g = np.zeros(N+1, dtype=np.int64)
    for m in range(1, N+1):
        ym = pow(y, m, P) * pow(m, P-2, P) % P
        g[m::m] = (g[m::m] + ym) % P
    return g
def coeff_batch(E, js, y_of_j, N, P):
    L = np.stack([logseries(y_of_j(j), N, P) for j in js])
    Ls = np.zeros((E.shape[0], N+1), dtype=np.int64)
    for c in range(len(js)):
        Ls = (Ls + (E[:, c:c+1] % P) * L[c][None, :]) % P
    kg = (np.arange(N+1)[None, :] * Ls) % P
    f = np.zeros_like(Ls); f[:, 0] = 1
    for n in range(1, N+1):
        s = np.zeros(E.shape[0], dtype=np.int64)
        for k in range(1, n+1):
            s = (s + mulmod(kg[:, k], f[:, n-k], P)) % P
        f[:, n] = mulmod(s, np.full_like(s, pow(n, P-2, P)), P)
    return f[:, N]
if __name__ == "__main__":
    t, a, N, J, Emax = map(int, sys.argv[1:6])
    js = list(range(-J, J+1))
    Es = np.array([e for e in itertools.product(range(-Emax, Emax+1), repeat=len(js)) if sum(e) == 1], dtype=np.int64)
    alive = np.ones(len(Es), dtype=bool)
    print(f"t^a = {t}^{a}, N = {N}, |j| <= {J}, |e| <= {Emax}: {len(Es)} products", flush=True)
    for L in (t, t*t):
        if L > t**a: break
        P = prime1(L); g = rootL(P, L, t)
        idx = np.nonzero(alive)[0]
        c = coeff_batch(Es[idx], js, lambda j: pow(g, j % L, P), N, P)
        alive[idx[c != 0]] = False
        print(f"  root of order {L} (P = {P}): {alive.sum()} products with D(g) = 0 mod P", flush=True)
    print("left after the screen:", int(alive.sum()), [tuple(x) for x in Es[alive][:8]])
