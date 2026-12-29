"""Does Proposition T extend?  For t and modulus T, n in a progression with T | p(n): pieces of the t-weight w mod M
(M = t, t^2), N_j = sum_{w = j mod M} a_t(n - t w) r_t(w); print how many are not multiples of T.
Usage: python3 propT_t.py t T M n [n ...]"""
import sys
sys.path.insert(0, '../k27')
from inv_t import core_series
t, T, M = map(int, sys.argv[1:4])
for n in map(int, sys.argv[4:]):
    at = core_series(t, n)
    L = n // t
    r = [1] + [0]*L
    for _ in range(t):
        for k in range(1, L+1):
            for i in range(k, L+1): r[i] += r[i-k]
    N = [0]*M
    for w in range(L+1): N[w % M] += at[n - t*w]*r[w]
    print(f"t={t} T={T} pieces w mod {M}, n={n}: p(n) mod T = {sum(N) % T}; pieces not mult. of T: {sum(1 for x in N if x % T)} {[x % T for x in N]}", flush=True)
