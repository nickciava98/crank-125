"""Referee: enumerazione diretta e indipendente (nessun import dal progetto) di R1'(K) e delle distribuzioni di
L_{a,j} = a*Q(c) + j*Q(m); controllo di Lemma N per enumerazione; |R1'| contro i valori delle note."""
import itertools, sys
from collections import Counter
KMAX = int(sys.argv[1])
NMAX = 5 * KMAX + 4
def Q(x): return sum(i * i * x[i] for i in range(5)) % 5
R = 1
while 2.5 * R * R - 4 * R <= NMAX + 2: R += 1
cores = []
for c1, c2, c3, c4 in itertools.product(range(-R, R + 1), repeat=4):
    c = (-(c1 + c2 + c3 + c4), c1, c2, c3, c4)
    s = (5 * sum(x * x for x in c)) // 2 + sum(i * c[i] for i in range(5))
    if s <= NMAX: cores.append((s, Q(c)))
def necklaces(k):
    out = []
    for m in itertools.product(range(k + 1), repeat=4):
        m4 = k - sum(m)
        if m4 < 0: continue
        mm = m + (m4,)
        if min(mm) != 0: continue
        if sum(i * mm[i] for i in range(5)) % 5: continue
        out.append(mm)
    return out
NK = {k: Counter(Q(m) for m in necklaces(k)) for k in range(1, NMAX + 1) if k % 5}
E = {1: {0: 1}, 4: {0: -1}, 2: {0: 1, 2: 1, 3: 1}, 3: {1: 1, 4: 1}}
badN = []
for k, d in NK.items():
    diff = [d[v] - E[k % 5].get(v, 0) for v in range(5)]
    if len(set(diff)) != 1 or sum(d.values()) != (k ** 3 + 5 * k) // 6: badN.append(k)
print(f"Lemma N per enumerazione, k <= {NMAX}, 5 non | k: discordanze {badN}", flush=True)
def parts(n, mx=None):
    if mx is None: mx = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, mx), 0, -1):
        for r in parts(n - p, p): yield (p,) + r
def core_quot(lam):
    B = len(lam) + (-len(lam)) % 5 or 5
    L = list(lam) + [0] * (B - len(lam))
    beta = [L[i] + B - 1 - i for i in range(B)]
    quo = []
    for r in range(5):
        x = sorted([b // 5 for b in beta if b % 5 == r])
        q = sorted([x[i] - i for i in range(len(x))], reverse=True)
        quo.append(tuple(v for v in q if v > 0))
    return quo
def const_tower(p):
    while True:
        qq = core_quot(p)
        if len(set(qq)) > 1: return False
        if not qq[0]: return True
        p = qq[0]
PI = Counter()
for s in range(0, NMAX // 5 + 1):
    PI[s] = sum(1 for p in parts(s) if const_tower(p))
print("pi a torre costante:", [PI[s] for s in range(NMAX // 5 + 1)], flush=True)
cs = Counter(cores)
for K in range(KMAX + 1):
    N = 5 * K + 4
    dist = {(a, j, be): Counter() for a in range(1, 5) for j in range(1, 5) for be in range(5)}
    tot = 0
    for (s, u), mc in cs.items():
        for pis in range(0, (N - s) // 5 + 1):
            t = N - s - 5 * pis
            if t <= 0 or t % 5 == 0 or not PI[pis]: continue
            for k in range(1, t + 1):
                if t % k: continue
                for qv, nc in NK[k].items():
                    w = mc * nc * PI[pis]; tot += w
                    for (a, j, be), D in dist.items(): D[(a * u + j * qv + be * s) % 5] += w
    eq = [aj for aj, D in dist.items() if len({D[v] for v in range(5)}) == 1]
    print(f"K={K} |R1'|={tot} terne (a,j,beta) equidistribuite {len(eq)}/80; con beta != 0: {sum(1 for e in eq if e[2])}", flush=True)
