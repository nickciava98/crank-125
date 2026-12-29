"""k55: rotazioni parziali sul terminale di A0. Per v in A4 (cariche, sum v = 0), N = <v,v>, b_i = <rho_i, v>:
R(rho)_i = rho_i + ((b_{i-1} - b_i)/N) v  (indici mod 5): ruota fra i cinque rho la componente lungo v e lascia ferma
la parte ortogonale. Dominio D_v: b_i tutti congrui mod N e l(v) * sum_j (b_j - b_4)/N = 0 (mod 5), l(c) = sum i c_i.
Controlli su tutte le 5-uple di 5-nuclei veri con totale <= Smax: R conserva la taglia totale, mu' = sum i|rho_i|
(mod 5) e il dominio, R^5 = id, R e' iniettiva su D_v, i punti fissi sono le 5-uple con b costante."""
import sys, itertools
from collections import Counter, defaultdict
sys.path.insert(0, "../toolkit")
import ctk

Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 19
cores = [(s, tuple(c)) for s, c in ctk.cores_upto(5, Smax)]
size = {c: s for s, c in cores}
def ip(a, b): return sum(x * y for x, y in zip(a, b))
def ell(c): return sum(i * x for i, x in enumerate(c)) % 5
for s, c in cores: assert ell(c) == s % 5
kap = Counter(s for s, c in cores if s % 5 != 4)      # kappa' per taglia (residuo <= 3)

DIRS = {"e0-e1": (1, -1, 0, 0, 0), "e1-e2-e3+e4": (0, 1, -1, -1, 1), "e1+e4-2e0": (-2, 1, 0, 0, 1)}
by_size = defaultdict(list)
for s, c in cores: by_size[s].append(c)


def tuples(total):
    """5-uple di nuclei con somma delle taglie <= total (generatore)."""
    def rec(k, left, acc):
        if k == 5: yield tuple(acc); return
        for s in range(left + 1):
            for c in by_size[s]:
                acc.append(c); yield from rec(k + 1, left - s, acc); acc.pop()
    yield from rec(0, total, [])


for name, v in DIRS.items():
    N = ip(v, v); lv = ell(v)
    def inD(t):
        b = [ip(r, v) for r in t]
        if any((x - b[4]) % N for x in b): return False
        return (lv * sum((x - b[4]) // N for x in b)) % 5 == 0
    def R(t):
        b = [ip(r, v) for r in t]
        return tuple(tuple(r[k] + ((b[i - 1] - b[i]) // N) * v[k] for k in range(5)) for i, r in enumerate(t))
    nD = nfix = 0; bad = 0; img = set()
    for t in tuples(Smax):
        S = sum(size[r] for r in t); mu = sum(i * size[r] for i, r in enumerate(t)) % 5
        if not inD(t): continue
        nD += 1
        u = R(t)
        if any(x not in size for x in u): bad += 1; continue
        if sum(size[r] for r in u) != S or sum(i * size[r] for i, r in enumerate(u)) % 5 != mu or not inD(u): bad += 1
        x = t
        for _ in range(5): x = R(x)
        if x != t: bad += 1
        if u == t: nfix += 1
        if u in img: bad += 1
        img.add(u)
    print(f"v = {name} (N = {N}, l(v) = {lv}): 5-uple in D_v con totale <= {Smax}: {nD}, punti fissi {nfix}, violazioni {bad}")
