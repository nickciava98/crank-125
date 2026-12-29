"""Theorem W2 for t = 5, 7, 11 (row 6): fibres mod t^3 of two invariants of the t^2-cores of N.

A t^2-core g <-> (kappa; kappa_0..kappa_{t-1}): t-core and t-quotient, whose components are t-cores; s_r = |kappa_r|,
S = sum s_r, |g| = |kappa| + t S.  Ordered fibre of (s_r): a_t(N - tS) prod a_t(s_r).
Invariants: Mt = multiset (s_r mod t); St2 = S mod t^2.  Prints, for each N, how many fibres are not multiples of
t^3 (and the total a_{t^2}(N) mod t^3 as a check).
Usage: python3 inv_t.py t N [N ...]
"""
import sys
import itertools
from math import factorial
from collections import Counter, defaultdict


def core_series(t, M):
    num = [0] * (M + 1); num[0] = 1
    for k in range(1, M // t + 1):
        for _ in range(t):
            for i in range(M, t * k - 1, -1):
                num[i] -= num[i - t * k]
    out = num[:]
    for k in range(1, M + 1):
        for i in range(k, M + 1):
            out[i] += out[i - k]
    return out


def mul(a, b, L):
    out = [0] * (L + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(L + 1 - i):
                if b[j]:
                    out[i + j] += x * b[j]
    return out


def run(t, N):
    T3 = t ** 3
    at = core_series(t, N); at2 = core_series(t * t, N)
    L = N // t
    A = [[at[s] if s % t == rho else 0 for s in range(L + 1)] for rho in range(t)]
    cache = {}

    def pr(r):
        if r not in cache:
            cache[r] = A[r[0]] if len(r) == 1 else mul(pr(r[:-1]), A[r[-1]], L)
        return cache[r]
    Mt = {}; St2 = defaultdict(int); tot = 0
    for r in itertools.combinations_with_replacement(range(t), t):
        P = pr(r)
        k = factorial(t)
        for m in Counter(r).values():
            k //= factorial(m)
        v = 0
        for S in range(L + 1):
            if P[S]:
                x = P[S] * at[N - t * S]
                v += x; St2[S % (t * t)] += k * x
        Mt[r] = k * v; tot += k * v
    assert tot == at2[N]
    bm = sum(1 for v in Mt.values() if v % T3)
    bs = sum(1 for v in St2.values() if v % T3)
    print(f"t = {t}, N = {N}: a_(t^2)(N) = {tot % T3} mod {T3}; Mt fibres {len(Mt)}, not mult. of {T3}: {bm}; "
          f"St2 fibres {len(St2)}, not mult.: {bs}", flush=True)


if __name__ == "__main__":
    t = int(sys.argv[1])
    for N in map(int, sys.argv[2:]):
        run(t, N)
