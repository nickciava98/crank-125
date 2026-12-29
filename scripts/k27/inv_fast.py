"""Row 11, fast fibres by generating functions (cross-check of inv_fibers.py and larger N).

Invariant R_M = ordered vector (s_0 mod M, ..., s_4 mod M) of the 5-quotient sizes of a 25-core of N, optionally
with S mod M2.  Fibre(rho) = sum_S a5(N - 5S) [q^S] prod_r A_{rho_r}(q), A_rho(q) = sum_{s = rho mod M} a5(s) q^s.
Usage: python3 inv_fast.py M M2 N [N ...]   (M2 = 0: no S condition)
"""
import sys
from itertools import product
from inv_fibers import a5_series, a25_series


def mul(a, b, L):
    out = [0] * (L + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, L + 1 - i):
                y = b[j]
                if y:
                    out[i + j] += x * y
    return out


def run(M, M2, N):
    a5 = a5_series(N)
    L = N // 5
    A = [[a5[s] if s % M == rho else 0 for s in range(L + 1)] for rho in range(M)]
    # prefix products memoised on sorted tuples would be cheaper; M <= 25 keeps this fine for M = 5
    cache = {}

    def prod_of(rhos):
        if rhos in cache:
            return cache[rhos]
        if len(rhos) == 1:
            r = A[rhos[0]]
        else:
            r = mul(prod_of(rhos[:-1]), A[rhos[-1]], L)
        cache[rhos] = r
        return r

    bad = 0; tot = 0; nf = 0; ex = []
    for rhos in product(range(M), repeat=5):
        if tuple(sorted(rhos)) != rhos:
            continue  # fibre depends only on the multiset; ordered fibres are equal to it
        P = prod_of(rhos)
        groups = {}
        for S in range(L + 1):
            if P[S]:
                key = S % M2 if M2 else 0
                groups[key] = groups.get(key, 0) + P[S] * a5[N - 5 * S]
        for key, v in groups.items():
            nf += 1; tot += v * 0
            if v % 125:
                bad += 1
                if len(ex) < 4:
                    ex.append((rhos, key, v % 125))
    full = [1] + [0] * L
    for _ in range(5):
        full = mul(full, a5[:L + 1], L)
    assert sum(full[S] * a5[N - 5 * S] for S in range(L + 1)) == a25_series(N)[N]
    print(f"M = {M}, M2 = {M2}, N = {N}: sorted fibres {nf}, not multiple of 125: {bad}; e.g. {ex}")
    sys.stdout.flush()


if __name__ == "__main__":
    M, M2 = int(sys.argv[1]), int(sys.argv[2])
    for N in map(int, sys.argv[3:]):
        run(M, M2, N)
