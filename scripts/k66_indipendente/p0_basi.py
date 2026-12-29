import itertools
from common import *

NMAX = 210
cores = cores_by_size(NMAX)
g = core_gf(NMAX)
bad = [n for n in range(NMAX + 1) if len(cores.get(n, [])) != g[n]]
print("nuclei vs gf fino a", NMAX, "discordanze:", bad[:10])
print("primi conteggi:", [len(cores.get(n, [])) for n in range(15)])

# convenzione abaco: per ogni partizione |lam|<=22, core via abaco, verifica 5-nucleo e formula
badf = 0
nucleo_ok = 0
seen_core_charge = {}
tot = 0
for n in range(0, 23):
    for lam in partitions(n):
        d, beads, L = charges_of_partition(lam)
        core = core_from_beads(beads, L)
        tot += 1
        if sum(core) != core_size(d) or (n - sum(core)) % 5:
            badf += 1
        if has_5hook(core):
            nucleo_ok += 1
        if lam == core:
            seen_core_charge[d] = lam
print("partizioni controllate:", tot, "formula violata:", badf, "nuclei con 5-uncino:", nucleo_ok)
# biiezione: ogni c con size<=22 compare come carica di un nucleo
miss = [c for s in range(23) for c in cores.get(s, []) if c not in seen_core_charge]
print("cariche senza nucleo (size<=22):", len(miss))

nd = necklace_dist(60)
badn = [k for k in range(1, 61) if k % 5 and sum(nd[k]) != (k ** 3 + 5 * k) // 6]
print("collane (k^3+5k)/6, k<=60, 5∤k, discordanze:", badn)
# enumerazione esplicita per k<=30
bade = []
for k in range(1, 31):
    if k % 5 == 0:
        continue
    dist = [0] * 5
    for m in itertools.product(range(k + 1), repeat=4):
        s = sum(m)
        if s > k:
            continue
        mm = m + (k - s,)
        if min(mm) != 0 or sum(i * x for i, x in enumerate(mm)) % 5:
            continue
        dist[Q(mm)] += 1
    if dist != nd[k]:
        bade.append(k)
print("collane esplicite vs DP (k<=30): discordanze", bade)
print("distribuzione Q(m) collane k=1..9:", [(k, nd[k]) for k in range(1, 10) if k % 5])
