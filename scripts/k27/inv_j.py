"""Row 11: for N = 125j + 124, j = 0..J, count the fibres not multiple of 125 of three invariants of the 25-cores
(5-quotient sizes s_0..s_4, S = sum s_r):
 ord5  = ordered (s_r mod 5);  mult5 = multiset of (s_r mod 5);  S25 = S mod 25 (equivalently |kappa| mod 125).
Exact integers; the ordered fibre of a permutation of rho equals that of rho, multiset fibre = ordered x #orderings.
Usage: python3 inv_j.py J"""
import sys
from math import factorial
from collections import Counter
from inv_fibers import a5_series, a25_series
from inv_fast import mul

J = int(sys.argv[1])
NM = 125 * J + 124
A5 = a5_series(NM)
for j in range(J + 1):
    N = 125 * j + 124; L = N // 5
    A = [[A5[s] if s % 5 == rho else 0 for s in range(L + 1)] for rho in range(5)]
    cache = {}
    def pr(r):
        if r not in cache:
            cache[r] = A[r[0]] if len(r) == 1 else mul(pr(r[:-1]), A[r[-1]], L)
        return cache[r]
    bo = bm = 0; S25 = [0] * 25; tot = 0
    import itertools
    for r in itertools.combinations_with_replacement(range(5), 5):
        P = pr(r)
        v = sum(P[S] * A5[N - 5 * S] for S in range(L + 1))
        c = Counter(r); k = factorial(5)
        for m in c.values():
            k //= factorial(m)
        bo += (v % 125 != 0); bm += ((k * v) % 125 != 0); tot += k * v
        for S in range(L + 1):
            S25[S % 25] += k * P[S] * A5[N - 5 * S]
    assert tot == a25_series(N)[N] if j <= 3 else True
    print(j, N, "ord5 bad", bo, "/126 sorted", "mult5 bad", bm, "/126", "S25 bad", sum(1 for x in S25 if x % 125), "/25", flush=True)
