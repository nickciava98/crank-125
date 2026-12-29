"""Row 6: Pi(3,5) (|j| <= 3, |e_j| <= 5, sum e_j = 1, 902 839 products) at large N, level t^2 directly.
For a prime P = 1 (mod t^2), P < 2^26, and g of order t^2 in F_P, counts the e with [q^N] F_e(g^j, q) = 0 in F_P.
A nonzero value proves that D_e is not equidistributed mod t^2 (evaluation principle), hence (Lemma R) not mod t^a
for a >= 2; the zeros are only candidates and are rechecked with further primes.
Meet in the middle: left half j = -3..-1 (1 331 series), right half j = 0..3 (14 641 series), coefficient N of the
product = dot(a, reversed b).  Usage: prod5_big.py t N [nprimes]"""
import itertools, sys, time, numpy as np
t, N = int(sys.argv[1]), int(sys.argv[2]); NP = int(sys.argv[3]) if len(sys.argv) > 3 else 3
L = t * t
def isprime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True
def primes():
    p = (1 << 26) - ((1 << 26) % L) + 1
    while True:
        p -= L
        if isprime(p): yield p
def root(P):
    for h in range(2, P):
        g = pow(h, (P - 1) // L, P)
        if pow(g, L // t, P) != 1: return g
def run(P, g, only=None):
    def mul(a, b):
        r = np.zeros(N + 1, dtype=np.int64)
        for i in np.nonzero(a)[0]:
            r[i:] = (r[i:] + int(a[i]) * b[:N + 1 - i]) % P
        return r
    def one():
        f = np.zeros(N + 1, dtype=np.int64); f[0] = 1; return f
    base = {}
    for j in range(-3, 4):
        y = pow(g, j % L, P)
        ps = [0] * (N + 1); ps[0] = 1
        for k in range(1, N + 1):          # times 1/(1 - y q^k)
            for n in range(k, N + 1): ps[n] = (ps[n] + y * ps[n - k]) % P
        ps = np.array(ps, dtype=np.int64)
        qs = one()
        for k in range(1, N + 1):          # times (1 - y q^k)
            qs[k:] = (qs[k:] - (y * qs[:N + 1 - k]) % P) % P
        pw = {0: one()}
        for e in range(1, 6):
            pw[e] = mul(pw[e - 1], ps); pw[-e] = mul(pw[-(e - 1)], qs)
        base[j] = pw
    def half(jl):
        out = {}; cache = {(): one()}
        for e in itertools.product(range(-5, 6), repeat=len(jl)):
            if only is not None and not any(tuple(e) == (x[:len(jl)] if jl[0] < 0 else x[3:]) for x in only):
                continue
            for k in range(1, len(e) + 1):     # prefix products, computed once
                if e[:k] not in cache: cache[e[:k]] = mul(cache[e[:k - 1]], base[jl[k - 1]][e[k - 1]])
            out.setdefault(sum(e), []).append((e, cache[e]))
        return out
    A = half([-3, -2, -1]); B = half([0, 1, 2, 3])
    zeros = []; tot = 0
    for sa, la in A.items():
        lb = B.get(1 - sa)
        if not lb: continue
        MA = np.stack([f for _, f in la]); MB = np.stack([f[::-1] for _, f in lb])
        lo, hi = MA & 0x1FFF, MA >> 13           # < 2^13 each: 2^13 * 2^26 * 2302 < 2^51
        r = ((lo @ MB.T) % P + (((hi @ MB.T) % P) << 13)) % P
        tot += r.size
        for ia, ib in zip(*np.nonzero(r == 0)):
            zeros.append(tuple(la[ia][0]) + tuple(lb[ib][0]))
    return tot, zeros
t0 = time.time(); only = None
for k, P in zip(range(NP), primes()):
    g = root(P)
    tot, zeros = run(P, g, only)
    print(f"t = {t}, N = {N}, prime {k + 1}: P = {P}, g = {g} (order {L}): {tot} products checked, "
          f"{len(zeros)} zero values  [{time.time() - t0:.0f}s]", flush=True)
    if not zeros: break
    print("  candidates:", zeros[:20], flush=True)
    only = zeros
print("done", flush=True)
