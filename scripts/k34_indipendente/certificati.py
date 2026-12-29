import random, sys
from itertools import combinations
from carica import load

C0 = (0, 1, 1, 1, 0)

def subset_sum_bitset(vals, target):
    mask = (1 << (target + 1)) - 1
    bs = 1
    for v in vals:
        bs |= (bs << v) & mask
    return (bs >> target) & 1 == 1

def upto4(vals, target):
    """Esiste un sottoinsieme di <= 4 elementi distinti (per indice) con somma target?"""
    n = len(vals)
    if target in vals:
        return True
    pairs = {}
    for i, j in combinations(range(n), 2):
        pairs.setdefault(vals[i] + vals[j], []).append((i, j))
    if target in pairs:
        return True
    for k in range(n):
        for (i, j) in pairs.get(target - vals[k], []):
            if k != i and k != j:
                return True
    for s, lst in pairs.items():
        for (a, b) in pairs.get(target - s, []):
            for (i, j) in lst:
                if len({i, j, a, b}) == 4:
                    return True
    return False

def witness(vals, target, rng, tries=200):
    n = len(vals)
    for _ in range(tries):
        order = list(range(n)); rng.shuffle(order)
        R, used = target, []
        for i in order:
            if R - vals[i] >= 12_000_000:
                used.append(i); R -= vals[i]
        us = set(used)
        free = [i for i in range(n) if i not in us]
        pairs = {}
        for a, b in combinations(free, 2):
            pairs.setdefault(vals[a] + vals[b], (a, b))
        for k in free:
            ab = pairs.get(R - vals[k])
            if ab and k not in ab:
                W = used + [k, *ab]
                assert len(set(W)) == len(W) and sum(vals[i] for i in W) == target
                return W
        ab = pairs.get(R)
        if ab:
            return used + list(ab)
    return None

out = []
L124 = load("f_124_dp.txt"); L224 = load("f_224_dp.txt")
P124, P224 = sum(L124.values()), sum(L224.values())

# punto 2
t = P124 // 125; assert t * 125 == P124
c = L124[C0]; diff = t - c
others = [v for k, v in L124.items() if k != C0]
r2 = subset_sum_bitset(others, diff)
out.append(f"P2 t={t} |c|={c} t-|c|={diff} altre={len(others)} raggiungibile_subset_sum={r2} (min altra={min(others)})")

# punto 3
t3 = P224 // 125; assert t3 * 125 == P224
c3 = L224[C0]; d3 = t3 - c3
oth3 = [v for k, v in L224.items() if k != C0]
m = min(oth3); kmax = d3 // m
r3 = upto4(oth3, d3) if kmax <= 4 else None
out.append(f"P3 p={P224} t={t3} |c|={c3} t-|c|={d3} m={m} kmax={kmax} raggiungibile(<=4 celle)={r3}")

# punto 5
t5 = P124 // 5; assert t5 * 5 == P124
rng = random.Random(1)
cells = sorted(L124)
noW = []
for ci in cells:
    vals = [L124[k] for k in cells if k != ci]
    W = witness(vals, t5 - L124[ci], rng)
    if W is None:
        noW.append(ci)
out.append(f"P5 t={t5} celle={len(cells)} celle senza testimone esplicito={len(noW)} {noW[:10]}")
print("\n".join(out))
