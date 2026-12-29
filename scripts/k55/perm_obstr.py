"""k55: Proposizione A0-perm, controllo numerico.
(1) G1 = biiezioni affini z -> g(z - p0) + p0, g in Aut(A4) = S5 x {+-1}, che mandano nuclei in nuclei e conservano la
    taglia: calcolato per forza bruta su tutti i 5-nuclei di taglia <= 40 (atteso: {id, coniugio}).
(2) Classi di X'_S sotto Gamma = permutazioni dei 6 componenti x coniugio di ciascuno: per ogni classe (multinsieme di
    6 orbite {c, c'} con totale S) il numero di elementi di X'_S che contiene; si contano le classi con numero
    non multiplo di 5. Il conteggio totale deve ridare |X'_S| (controllo).
Uso: python k55/perm_obstr.py S [S ...]"""
import sys, itertools
from collections import Counter
sys.path.insert(0, "toolkit"); sys.path.insert(0, "../toolkit")
import ctk


def conjp(lam):
    lam = list(lam)
    return tuple(sum(1 for x in lam if x > i) for i in range(lam[0])) if lam else ()


def conj(c):
    # coniugio sulle cariche: c_i -> -c_{4-i} (controllato sotto contro il coniugio delle partizioni)
    return tuple(-c[4 - i] for i in range(5))


Smax = max(int(a) for a in sys.argv[1:])
cores = [(s, tuple(c)) for s, c in ctk.cores_upto(5, max(Smax, 40))]
by = {c: s for s, c in cores}
# le cariche sono quelle dell'abaco: controllo che from_abacus dia un 5-nucleo della taglia giusta
part = {c: tuple(ctk.from_abacus(list(c), [()] * 5, 5)) for _, c in cores}
assert all(sum(part[c]) == s and tuple(ctk.core(list(part[c]), 5)) == part[c] for s, c in cores)

# (1) G1 per forza bruta sulle cariche: taglia = 5/2 |c|^2 + sum i c_i (c in Z^5, sum c = 0)
def size_c(c): return (5 * sum(v * v for v in c)) // 2 + sum(i * v for i, v in enumerate(c))
from fractions import Fraction as F
p0 = [F(2 - i, 5) for i in range(5)]
allc = [c for c in itertools.product(range(-4, 5), repeat=4)]
allc = [c + (-sum(c),) for c in allc]
allc = [c for c in allc if size_c(c) <= 40]
G1 = []
for perm in itertools.permutations(range(5)):
    for sg in (1, -1):
        def g(c): return [sg * c[perm[i]] for i in range(5)]
        t = [p0[i] - sg * p0[perm[i]] for i in range(5)]
        if any(x.denominator != 1 for x in t): continue
        ok = all(size_c([int(a + b) for a, b in zip(g(c), t)]) == size_c(c) for c in allc)
        if ok: G1.append((perm, sg))
print(f"(1) |G1| = {len(G1)} su {len(allc)} vettori di cariche con taglia <= 40: {G1}")
nsz = Counter(size_c(c) for c in allc); ncore = Counter(s for s, _ in cores)
assert all(nsz[m] == ncore[m] for m in range(41)), "cariche e nuclei non tornano"
print("    conteggio dei nuclei per taglia uguale fra cariche e ctk.cores_upto fino a 40")

# coniugio sui nuclei veri
orbit = {}
for s, c in cores:
    d = conj(c); assert by.get(d) == s and part[d] == conjp(part[c])
    orbit[c] = min(c, d)
reps = sorted({orbit[c] for _, c in cores}, key=lambda c: (by[c], c))
selfc = {c: conj(c) == c for c in reps}


def count_class(ms):
    """ms: tupla di 6 rappresentanti di orbita (con ripetizioni). Elementi di X'_S nella classe."""
    tot = 0
    for arr in set(itertools.permutations(ms)):
        r = [by[c] % 5 for c in arr]
        if max(r) > 3: return 0
        if sum(i * r[1 + i] for i in range(5)) % 5: continue
        tot += 1
    # ogni assegnazione di orbite ai posti si solleva in 2^(componenti non autoconiugati) 6-uple distinte
    n = tot * 2 ** sum(1 for c in ms if not selfc[c])
    # formula chiusa della Proposizione A0-perm: prod |O_u|^{m_u} * 144 / prod m_u!
    from math import factorial, prod
    m = Counter(ms)
    assert n == prod((1 if selfc[u] else 2) ** k for u, k in m.items()) * 144 // prod(factorial(k) for k in m.values()), (ms, n)
    assert 144 % prod(factorial(k) for k in m.values()) == 0
    return n


for S in sorted(int(a) for a in sys.argv[1:]):
    R = [c for c in reps if by[c] <= S and by[c] % 5 != 4]
    bad = 0; ncl = 0; tot = 0; ex = None
    def rec(start, left, k, acc):
        global bad, ncl, tot, ex
        if k == 0:
            if left == 0:
                n = count_class(tuple(acc))
                if n:
                    ncl += 1; tot += n
                    if n % 5:
                        bad += 1
                        if ex is None or len(set(acc)) == 6 and len(set(ex[0])) < 6: ex = (tuple(acc), n)
            return
        for i in range(start, len(R)):
            s = by[R[i]]
            if s * k > left: break
            acc.append(R[i]); rec(i, left - s, k - 1, acc); acc.pop()
    rec(0, S, 6, [])
    print(f"(2) S = {S}: |X'_S| = {tot} (mod 5: {tot % 5}), classi {ncl}, classi con numero non multiplo di 5: {bad}")
    if ex: print(f"    esempio: taglie {[by[c] for c in ex[0]]}, nuclei {ex[0]}, elementi nella classe {ex[1]} (mod 5: {ex[1] % 5})")
