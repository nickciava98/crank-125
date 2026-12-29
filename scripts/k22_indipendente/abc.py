from collections import Counter
from functools import lru_cache
from base import *
import cores

t = 5
NMAX = 374
R = 14
allc, maxabs = cores.cores_up_to(t, NMAX, R)
assert maxabs < R, maxabs
for n, L in allc.items():
    for k in L:
        assert sum(k) == n
print(f"5-nuclei fino a {NMAX} enumerati (|carica|<= {maxabs} < {R})")
# extra check: hook-definition on a sample of the listed cores
chk = 0
for n in (124, 249):
    for k in allc[n]:
        assert is_core(k, t)
        chk += 1
print(f"controllo uncini sui nuclei di 124 e 249: {chk} tutti 5-nuclei")


@lru_cache(None)
def W(s):
    """Counter j -> number of 5-tuples (Q_0..Q_4) with sum|Q_i|=s and sum i|Q_i| = j mod 5"""
    res = Counter()
    for m in itertools.product(range(s + 1), repeat=4):
        last = s - sum(m)
        if last < 0:
            continue
        ms = list(m) + [last]
        prod = 1
        for x in ms:
            prod *= p(x)
        res[sum(i * ms[i] for i in range(5)) % 5] += prod
    return res


def crank_direct(lam):
    r = rvec(lam, t)
    c1 = (2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5
    s = s_formula(r, t)
    if s % 5 == 0:
        return (c1, (r[2] - r[3]) % 5)
    core, quot = abacus(lam, t)
    return (c1, sum(i * sum(quot[i]) for i in range(5)) % 5)


def crank_dist(n):
    dist = Counter()
    for s in range(n // t + 1):
        for k in allc.get(n - t * s, []):
            r = rvec(k, t)
            c1 = (2 * r[1] - r[2] + r[3] - 2 * r[4]) % 5
            if s % 5 == 0:
                dist[(c1, (r[2] - r[3]) % 5)] += tuples_count(5, s)
            else:
                for j, v in W(s).items():
                    dist[(c1, j)] += v
    return dist


for n in (4, 9, 14, 19, 24, 29, 34, 39, 44, 49):
    bf = Counter(crank_direct(l) for l in partitions(n))
    cq = crank_dist(n)
    assert bf == cq, n
    print(f"n={n}: forza bruta = nucleo x quoziente; p={p(n)}; classi {len(bf)}, valori {sorted(set(bf.values()))}")

print("\n(a)")
d = crank_dist(124)
print("p(124) =", p(124), " somma classi =", sum(d.values()))
print("numero classi:", len(d), " valori distinti:", sorted(set(d.values())))

print("\n(b)")
for n in (124, 249, 374):
    L = allc[n]
    vals = set(tuple(x % 5 for x in rvec(k, t)) for k in L)
    vals_raw = set(tuple(rvec(k, t)) for k in L)
    print(f"n={n}: nuclei {len(L)}, r-vettori mod 5 distinti {len(vals)} (r-vettori interi distinti {len(vals_raw)})")

print("\n(c)")
T = [0] * 5
for s in range(124 // 5 + 1):
    T[s % 5] += len(allc.get(124 - 5 * s, [])) * tuples_count(5, s)
print("T_j =", T, " somma =", sum(T))
print("T_j / 125 =", [x / 125 for x in T], " resti mod 125:", [x % 125 for x in T])
# brute-force cross-check of T_j on small n
for n in (24, 49):
    bf = [0] * 5
    for l in partitions(n):
        bf[s_formula(rvec(l, t), t) % 5] += 1
    cq = [0] * 5
    for s in range(n // 5 + 1):
        cq[s % 5] += len(allc.get(n - 5 * s, [])) * tuples_count(5, s)
    assert bf == cq
    print(f"  controllo n={n}: forza bruta T_j = {bf} = metodo nucleo x quoziente")
