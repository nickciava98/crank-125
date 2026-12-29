"""k55: Proposizione A0-mult. Classi di X'_S per multinsieme delle sei taglie: |classe| = prod_u a5(u)^{m_u} * 144/prod m_u!
(stesso conteggio di A0-perm con 'orbita' = tutti i nuclei di una taglia; vale perche' l'appartenenza a X'_S dipende solo
dalle taglie). Un'azione libera di Z/5 che conserva il multinsieme delle taglie richiede 5 | |classe| per ogni classe.
Per ogni bersaglio S = 25k + 19 <= Smax: (1) una classe con |classe| non multiplo di 5 (cerca taglie con a5 != 0 mod 5);
(2) controllo: la somma delle classi ridà |X'_S| a S = 19, 44 (da confrontare con xprime_gf_out).
Uso: python k55/multitaglie.py Smax"""
import sys, itertools
from math import factorial, prod
from collections import Counter, defaultdict
sys.path.insert(0, "../toolkit")
import ctk
Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
# a5(m) esatto dalla formula di Garvan-Kim-Stanton: a5(n-1) = sum_{d|n} (d/5) n/d, controllata sui nuclei veri fino a 60
def leg(d): return [0, 1, -1, -1, 1][d % 5]
a5 = [sum(leg(d) * (n // d) for d in range(1, n + 1) if n % d == 0) for n in range(1, Smax + 2)]
small = Counter(s for s, c in ctk.cores_upto(5, 60))
assert all(a5[m] == small[m] for m in range(61)), "formula di a5 non torna"
good = [m for m in range(Smax + 1) if m % 5 != 4 and a5[m] % 5]
print(f"a5(m) controllata sui nuclei veri fino a 60; taglie con residuo <= 3 e a5 non multiplo di 5 fino a {Smax}: {len(good)}")
gset = set(good)
miss = []
for S in range(19, Smax + 1, 25):
    ex = None
    for a, b, c, d in itertools.product([0, 1, 2, 3, 5, 6, 7, 8], repeat=4):
        rest = S - a - b - c - d
        for e in good:
            f = rest - e
            if f < 0: break
            if f in gset:
                ms = (a, b, c, d, e, f); m = Counter(ms)
                n = prod(a5[u] ** k for u, k in m.items()) * 144 // prod(factorial(k) for k in m.values())
                if n % 5: ex = (ms, n % 5); break
        if ex: break
    if ex is None: miss.append(S)
    elif S <= 119 or S % 250 == 19: print(f"S = {S}: classe {sorted(ex[0])}, |classe| = {ex[1]} (mod 5)")
print(f"bersagli S = 25k + 19 <= {Smax} senza una classe trovata: {miss}")
# (2) controllo dei totali per S <= 44 (somma sulle classi = |X'_S|)
for S in (19, 44):
    tot = 0
    sizes = [m for m in range(S + 1) if m % 5 != 4 and a5[m]]
    def rec(start, left, k, acc):
        global tot
        if k == 0:
            if left == 0:
                m = Counter(acc)
                tot += prod(a5[u] ** kk for u, kk in m.items()) * 144 // prod(factorial(kk) for kk in m.values())
            return
        for i in range(start, len(sizes)):
            if sizes[i] * k > left: break
            acc.append(sizes[i]); rec(i, left - sizes[i], k - 1, acc); acc.pop()
    rec(0, S, 6, [])
    print(f"S = {S}: somma delle classi per multinsieme di taglie = {tot}")
