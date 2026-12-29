# Row 2/3 family GKS-lin: s = a.c + b.m mod M. Screening of ALL (a mod M, multiset b mod M) at level M = 25
# with float64 BLAS modulo small primes P = 1 mod 125 (exact: residues < 2^21, 25 products < 2^47),
# then exact confirmation in Z[omega] of every pair that vanishes modulo all primes.
import os, sys, numpy as np, itertools, time
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "5")
from k04_gks import Exact, is_zero, isprime
def small_primes(k):
    out = []; p = (2**21)//125*125 + 1
    while len(out) < k:
        p -= 125
        if isprime(p): out.append(p)
    return out
def root(P, M):
    for h in range(2, 10**6):
        g = pow(h, (P-1)//M, P)
        if M == 1 or pow(g, M//5, P) != 1: return g
def tables(ex, P, M, A, Bm):
    g = root(P, M); pw = np.array([pow(g, e, P) for e in range(M)], dtype=np.int64)
    cs = np.array([c for c, _ in ex.C], dtype=np.int64); cj = np.array([(ex.n - sz)//5 for _, sz in ex.C])
    J = ex.J
    T = np.zeros((len(A), J+1), dtype=np.int64)
    E = pw[(A @ cs.T) % M]
    for j in range(J+1):
        s = cj == j
        if s.any(): T[:, j] = E[:, s].sum(axis=1) % P
    p = np.array(ex.p, dtype=np.int64) % P; m = np.arange(J+1)
    Pm = np.zeros((len(Bm), J+1), dtype=np.int64); Pm[:, 0] = 1
    for r in range(5):
        f = (p[None, :] * pw[(Bm[:, r:r+1] * m[None, :]) % M]) % P
        new = np.zeros_like(Pm)
        for j in range(J+1):
            new[:, j:] = (new[:, j:] + Pm[:, j:j+1] * f[:, :J+1-j]) % P
        Pm = new
    return T.astype(np.float64), Pm.astype(np.float64)
def screen(n, M, A, Bm, nprimes=3, block=1500):
    ex = Exact(n)
    cand = None
    for P in small_primes(nprimes):
        T, Pm = tables(ex, P, M, A, Bm)
        hits = set()
        for i0 in range(0, len(A), block):
            R = np.fmod(T[i0:i0+block] @ Pm.T, P)
            ia, ib = np.nonzero(R == 0)
            hits.update(zip((ia + i0).tolist(), ib.tolist()))
        cand = hits if cand is None else cand & hits
        print(f"  prime {P}: {len(hits)} zeros, intersection {len(cand)}", flush=True)
    exact = [(i, j) for i, j in cand if is_zero(ex.V(tuple(A[i]), tuple(Bm[j]), M), M)]
    return ex, exact
if __name__ == "__main__":
    n = int(sys.argv[1]); M = int(sys.argv[2])
    A = np.array([(0,)+a for a in itertools.product(range(M), repeat=4)], dtype=np.int64)
    Bm = np.array(list(itertools.combinations_with_replacement(range(M), 5)), dtype=np.int64)
    t = time.time()
    ex, Z = screen(n, M, A, Bm)
    print(f"n={n} M={M}: |A|={len(A)} |B multisets|={len(Bm)}; exact zeros of V_M: {len(Z)}  ({time.time()-t:.0f}s)")
    # keep those that also vanish at the lower levels (equidistribution mod M)
    full = []
    for i, j in Z:
        a, b = tuple(A[i]), tuple(Bm[j]); ok = True; L = M//5
        while L >= 5:
            if not is_zero(ex.V(tuple(x % L for x in a), tuple(x % L for x in b), L), L): ok = False; break
            L //= 5
        if ok: full.append((a, b))
    print(f"equidistributed mod {M} (all levels): {len(full)}")
    for a, b in full[:20]: print("   a =", a, " b =", b)
    np.save(f"cache/k05_{n}_{M}.npy", np.array([list(a)+list(b) for a, b in full], dtype=np.int64).reshape(-1, 10))
