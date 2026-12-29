# Synthetic test of the exact mod-5 / mod-25 lifting logic against brute force.
import numpy as np, itertools, k03_lift, k02_mod5, random
random.seed(1)
stats = [0, 1, 2]
# objects: build a set where some combos are equidistributed mod 25: X = (u, v, w) with u uniform-ish
objs = []
for u in range(25):
    for v in range(5):
        for rep in range(3):
            objs.append((u, (7*u + v) % 125, random.randrange(125)))
objs = [tuple(x % 125 for x in o) for o in objs]
def fake_hist(n, spec, procs=None, lin=None):
    shape = [m for _, m in spec]; H = np.zeros(shape, dtype=np.uint64)
    for o in objs:
        X = list(o) + [0]*18
        idx = []
        for s, m in spec:
            v = sum(c*x for c, x in zip(lin[s-100], X)) % 125 if s >= 100 else X[s]
            idx.append(v % m)
        H[tuple(idx)] += 1
    return H
k03_lift.hist = fake_hist; k02_mod5.hist = fake_hist
def equi(a, M):
    h = [0]*M
    for o in objs: h[sum(c*x for c, x in zip(a, o)) % M] += 1
    return len(set(h)) == 1
H, lines = k02_mod5.run(0, stats)
brute5 = sorted(a for a in itertools.product(range(5), repeat=3) if any(a) and a[next(i for i,x in enumerate(a) if x)] == 1 and equi(a, 5))
print("mod5 ok:", brute5 == lines, len(lines))
ok = True
for a5 in lines:
    L = k03_lift.vec(stats, a5)
    bs = set(k03_lift.lift(0, stats, L, 25))
    br = {b for b in itertools.product(range(5), repeat=3) if equi([a5[i] + 5*b[i] for i in range(3)], 25)}
    ok &= (bs == br)
    print(a5, len(bs), len(br))
print("mod25 ok:", ok)
