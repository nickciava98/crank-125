"""Theorem W2 on the partitions, t = 5, 7, 11: fibres on P_n of Mt (multiset of the t-quotient sizes mod t of the
t^2-core) and St2 (their sum mod t^2), counted as sum_w r_{t^2}(w) * fibre over the t^2-cores of n - t^2 w.
Usage: python3 inv_tP.py t n"""
import sys, itertools
from math import factorial
from collections import Counter, defaultdict
from inv_t import core_series, mul

t, n = int(sys.argv[1]), int(sys.argv[2]); T3 = t ** 3; t2 = t * t
at = core_series(t, n)
r = [1] + [0] * (n // t2)
for _ in range(t2):
    for k in range(1, n // t2 + 1):
        for i in range(k, n // t2 + 1):
            r[i] += r[i - k]
L = n // t
A = [[at[s] if s % t == rho else 0 for s in range(L + 1)] for rho in range(t)]
cache = {}
def pr(x):
    if x not in cache:
        cache[x] = A[x[0]] if len(x) == 1 else mul(pr(x[:-1]), A[x[-1]], L)
    return cache[x]
Mt = defaultdict(int); St2 = defaultdict(int); tot = 0
for rho in itertools.combinations_with_replacement(range(t), t):
    P = pr(rho); k = factorial(t)
    for m in Counter(rho).values():
        k //= factorial(m)
    for S in range(L + 1):
        if not P[S]:
            continue
        for w in range(n // t2 + 1):
            N = n - t2 * w
            if N - t * S < 0:
                break
            x = k * P[S] * at[N - t * S] * r[w]
            Mt[rho] += x; St2[S % t2] += x; tot += x
pp = [1] + [0] * n
for k in range(1, n + 1):
    for i in range(k, n + 1):
        pp[i] += pp[i - k]
p = pp[n]
assert tot == p, (tot, p)
print(f"t = {t}, n = {n}: p(n) = {p % T3} mod {T3}; Mt fibres not mult. of {T3}: {sum(1 for v in Mt.values() if v % T3)}"
      f"/{len(Mt)}; St2: {sum(1 for v in St2.values() if v % T3)}/{len(St2)}", flush=True)
