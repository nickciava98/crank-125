"""k67, controllo indipendente di t7_counts: |A₀(7)(K)| per K ≤ 3 per enumerazione diretta (7-nuclei per abaco,
7-uple di partizioni, rappresentante con Σ i|Q_i| ≡ 0) e p(n) da sympy; confronta |A₀| ≡ 3·p(49K + 47)/49 (mod 7)."""
from itertools import product
from sympy.functions.combinatorial.numbers import partition as npartitions
from functools import lru_cache
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k): yield (k,) + r
def is_core(lam, t):
    beta = {lam[i] - i + len(lam) - 1 for i in range(len(lam))}      # β-numeri: nessun β - t libero ⇒ nucleo
    return all(b - t < 0 or (b - t) in beta for b in beta)
@lru_cache(None)
def ncore(s): return sum(1 for l in parts(s) if is_core(l, 7))
@lru_cache(None)
def p(n): return sum(1 for _ in parts(n))
def tuples(w):                                                     # numero di 7-uple di peso w con Σ i|Q_i| ≡ 0
    tot = 0
    for sz in product(range(w + 1), repeat=6):
        a = w - sum(sz)
        if a < 0: continue
        z = (a,) + sz
        if sum(i * z[i] for i in range(7)) % 7: continue
        c = 1
        for x in z: c *= p(x)
        tot += c
    return tot
for K in range(3):
    N = 7 * K + 5
    A0 = sum(ncore(N - w) * tuples(w) for w in range(1, N + 1) if w % 7)
    q = npartitions(49 * K + 47) // 49
    print(f"K={K}: |A0(7)| = {A0}, mod 7 = {A0 % 7}, 3·p(n)/49 mod 7 = {3 * q % 7}")
