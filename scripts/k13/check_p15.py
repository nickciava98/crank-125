# Independent check of p15 at small n: statistics recomputed in Python, character sums exact (counts mod 5 classes).
import sys, random, itertools
def parts(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for p in range(min(n, m), 0, -1):
        for r in parts(n-p, p): yield (p,) + r
def crank(l):
    w = l.count(1)
    return l[0] if w == 0 else sum(1 for x in l if x > w) - w
def quot_sizes(l):
    B = 5*((len(l)+4)//5) or 5
    beta = sorted((l[i] if i < len(l) else 0) - (i+1) + B for i in range(B))
    out = []
    for r in range(5):
        lev = sorted(b//5 for b in beta if b % 5 == r)
        out.append(sum(v - j for j, v in enumerate(lev)) if not LQ else sum(1 for j, v in enumerate(lev) if v - j > 0))
    return out
def stats(l):
    L = len(l); d = sum(1 for i, x in enumerate(l) if x >= i+1)
    bg = sum((1 if i % 2 == 0 else -1) for i, x in enumerate(l) if x % 2)
    return [crank(l), L, l[0], d, l.count(1), len(set(l)), bg, sum(x % 2 for x in l),
            sum(i*x for i, x in enumerate(l)), sum(x*x for x in l)] + (core_stats(l) if CORE else quot_sizes(l))
def core_stats(l):
    # independent route: remove rim 5-hooks until none is left, then charges from the beta-set of the core
    mu = list(l)
    while True:
        hk = None
        for i in range(len(mu)):
            for j in range(mu[i]):
                arm = mu[i] - j - 1; leg = sum(1 for k in range(i+1, len(mu)) if mu[k] > j)
                if arm + leg + 1 == 5: hk = (i, j); break
            if hk: break
        if not hk: break
        B = len(mu) + 5; beta = sorted({mu[i] - (i+1) + B for i in range(len(mu))} | set(range(0, B - len(mu))))
        beta = [x for x in beta]  # beads
        # remove a 5-hook: move some bead down by 5 into an empty spot
        S = set(beta)
        for x in sorted(S, reverse=True):
            if x - 5 >= 0 and x - 5 not in S: S.remove(x); S.add(x - 5); break
        bs = sorted(S, reverse=True); mu = [b - (B - 1 - i) for i, b in enumerate(bs)]; mu = [x for x in mu if x > 0]
    B = 5*((len(l)+4)//5) or 5
    beta = [ (mu[i] if i < len(mu) else 0) - (i+1) + B for i in range(B)]
    cnt = [sum(1 for b in beta if b % 5 == r) for r in range(5)]
    return [cnt[r] - B//5 for r in range(4)] + [len(mu)]
LQ = len(sys.argv) > 4 and sys.argv[4] == 'lq'
CORE = len(sys.argv) > 4 and sys.argv[4] == 'core'
n = int(sys.argv[1]); c = tuple(map(int, sys.argv[2].split(','))); zf = sys.argv[3]
X = [stats(l) for l in parts(n)]
def equi(a):
    h = [0]*5
    for x in X: h[sum(u*v for u, v in zip(a, x)) % 5] += 1
    return len(set(h)) == 1
Z = {tuple(map(int, s.split(','))) for s in open(zf)}
bad = [a for a in Z if not equi(a)]
print("listed zeros", len(Z), "not equidistributed among them", len(bad))
random.seed(1); miss = 0
for _ in range(20000):
    a = c + tuple(random.randrange(5) for _ in range(12))
    if a not in Z and equi(a): miss += 1
print("random sample 20000: equidistributed but not listed", miss)
# exhaustive on the slice b3..b8 = 0 (6 free coordinates: BG, odd, n(lambda), sumsq, m0..m4 partially)
for fixed in ((0,)*6,):
    ex = 0; mism = 0
    for rest in itertools.product(range(5), repeat=6):
        a = c + fixed + rest
        e = equi(a); ex += e
        if e != (a in Z): mism += 1
    print("slice b3..b8=0, 5^6 vectors: equidistributed", ex, "mismatches", mism)
