"""Pre-check of the Lean certificate Prod5 (row 5/12): same prime P = 2147482501 and g = 1630951676 (order 25) as
Series.lean; for N = 74, 99, 124 counts the e in Pi(3,5) (|j| <= 3, |e_j| <= 5, sum e_j = 1) with
[q^N] F_e(g^j, q) = 0 in F_P.  Zero count 0 means check5 N = true."""
import itertools, sys, numpy as np
P, g = 2147482501, 1630951676
assert pow(g, 25, P) == 1 and pow(g, 5, P) != 1
def mul(a, b, N):
    r = np.zeros(N+1, dtype=object)
    for i in range(N+1):
        if a[i]: r[i:] = (r[i:] + a[i]*b[:N+1-i]) % P
    return r
def pser(y, N):   # prod_k 1/(1 - y q^k)
    f = np.zeros(N+1, dtype=object); f[0] = 1
    for k in range(1, N+1):
        for n in range(k, N+1): f[n] = (f[n] + y*f[n-k]) % P
    return f
def qser(y, N):
    f = np.zeros(N+1, dtype=object); f[0] = 1
    for k in range(1, N+1):
        for n in range(N, k-1, -1): f[n] = (f[n] - y*f[n-k]) % P
    return f
def one(N):
    f = np.zeros(N+1, dtype=object); f[0] = 1; return f
for N in [int(x) for x in sys.argv[1:]] or (74, 99, 124):
    js = range(-3, 4); es = range(-5, 6)
    base = {}
    for j in js:
        y = pow(g, j % 125, P); ps, qs = pser(y, N), qser(y, N)
        pw = {0: one(N)}
        for e in range(1, 6): pw[e] = mul(pw[e-1], ps, N); pw[-e] = mul(pw[-(e-1)], qs, N)
        base[j] = pw
    def half(jl):
        out = {}
        for e in itertools.product(es, repeat=len(jl)):
            f = one(N)
            for j, x in zip(jl, e): f = mul(f, base[j][x], N)
            out.setdefault(sum(e), []).append(np.array([int(v) for v in f], dtype=np.int64))
        return out
    A = half([-3, -2, -1]); B = half([0, 1, 2, 3])
    zeros = tot = 0
    for sa, la in A.items():
        lb = B.get(1 - sa)
        if not lb: continue
        MA = np.stack(la); MB = np.stack(lb)[:, ::-1]   # b_{N-i}
        # dot mod P in blocks to avoid overflow: split into 16-bit halves
        MA_lo, MA_hi = MA & 0xFFFF, MA >> 16
        r = ((MA_lo @ MB.T) % P + ((MA_hi @ MB.T) % P) * 65536) % P
        zeros += int((r == 0).sum()); tot += r.size
    print(f"N = {N}: {tot} products, {zeros} with zero evaluation in F_P", flush=True)
