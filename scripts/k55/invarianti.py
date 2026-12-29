"""k55: quali invarianti puo' conservare un'azione libera di Z/5 su X'_S (S = 25k + 19)? Un invariante I: X'_S -> insieme
finito e' compatibile solo se ogni fibra di I ha cardinalita' multipla di 5. Fibre contate esattamente modulo 5 per
convoluzione delle serie dei nuclei per residuo (a5 dalla formula di Garvan-Kim-Stanton, controllata sui nuclei veri).
Invarianti: residuo di kappa'; nodo (6 residui); T = somma intera dei residui (4, 9, 14); multinsieme dei 6 residui;
multinsieme dei 5 residui dei rho; (residuo di kappa', T).
Uso: python k55/invarianti.py Smax"""
import sys, itertools
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, "../toolkit")
import ctk
Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
N = Smax + 2
sig = np.zeros(N + 1, dtype=np.int64)
for d in range(1, N + 1):
    if d % 5: sig[d::d] += [0, 1, -1, -1, 1][d % 5] * (np.arange(d, N + 1, d) // d)
a5 = sig[1:]                     # a5[m] = sum_{d | m+1} (d/5) (m+1)/d
small = Counter(s for s, c in ctk.cores_upto(5, 60))
assert all(int(a5[m]) == small[m] for m in range(61))
C = {s: np.array([int(a5[m]) % 5 if m % 5 == s else 0 for m in range(Smax + 1)], dtype=np.int64) for s in range(4)}
def mul(a, b): return np.convolve(a, b)[:Smax + 1] % 5
# prodotti parziali con memo per i nodi
memo = {}
def prodC(res):
    key = tuple(res)
    if key not in memo:
        if len(res) == 1: memo[key] = C[res[0]]
        else: memo[key] = mul(prodC(res[:-1]), C[res[-1]])
    return memo[key]
nodes = [n for n in itertools.product(range(4), repeat=6) if sum(i * n[1 + i] for i in range(5)) % 5 == 0 and sum(n) % 5 == 4]
print(f"nodi di X': {len(nodes)}")
targets = list(range(19, Smax + 1, 25))
inv = {"residuo di kappa'": lambda n: n[0], "nodo": lambda n: n, "T": lambda n: sum(n),
       "multinsieme dei 6 residui": lambda n: tuple(sorted(n)), "multinsieme dei residui dei rho": lambda n: tuple(sorted(n[1:])),
       "(residuo di kappa', T)": lambda n: (n[0], sum(n))}
vals = {n: prodC(list(n)) for n in nodes}
for name, f in inv.items():
    fib = defaultdict(lambda: np.zeros(Smax + 1, dtype=np.int64))
    for n in nodes: fib[f(n)] = (fib[f(n)] + vals[n]) % 5
    badS = [S for S in targets if any(v[S] % 5 for v in fib.values())]
    print(f"{name}: {len(fib)} fibre; bersagli con una fibra non multipla di 5: {len(badS)} su {len(targets)}"
          + (f" (primi {badS[:5]})" if badS else ""))
tot = sum(vals.values()) % 5
print(f"controllo: |X'_S| mod 5 sui bersagli tutti nulli: {all(tot[S] == 0 for S in targets)}; a S = 4, 29: {tot[4]}, {tot[29]}")
fibT = defaultdict(lambda: np.zeros(Smax + 1, dtype=np.int64))
for n in nodes: fibT[sum(n)] = (fibT[sum(n)] + vals[n]) % 5
zero = [S for S in targets if all(v[S] == 0 for v in fibT.values())]
print(f"bersagli con tutte le fibre di T nulle mod 5 (e quindi ogni nodo, per la X'-dissezione): {zero}")
print(f"  (S - 19)/25 per questi: {[(S - 19) // 25 for S in zero]}")
