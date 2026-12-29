# Check the function f of Remark rem:C125rule on pairs of 5-cores,
# under the GKS charge convention and under an abacus convention.
import itertools
TMAX = 64
def gks_cores(nmax):
    out = {}
    R = int((2 * nmax / 5) ** 0.5) + 3
    for n1, n2, n3, n4 in itertools.product(range(-R, R + 1), repeat=4):
        v = (-(n1 + n2 + n3 + n4), n1, n2, n3, n4)
        sz = 5 * sum(x * x for x in v) // 2 + sum(i * x for i, x in enumerate(v))
        if sz <= nmax:
            out[v] = sz
    return out
def core_partition(v):
    # build partition from abacus: runner i has 5? beads; use B = 5*D beads with D large
    D = 20
    beads = []
    for i in range(5):
        for l in range(D + v[i]):
            beads.append(5 * l + i)
    beads.sort(reverse=True)
    B = len(beads)
    lam = [beads[j] - (B - 1 - j) for j in range(B)]
    return [x for x in lam if x > 0], B
def abacus_charges(lam):
    l = len(lam); B = 5 * (-(-l // 5)) if l else 0
    lam = lam + [0] * (B - l)
    beta = [lam[j] - (j + 1) + B for j in range(B)]
    cnt = [0] * 5
    for x in beta: cnt[x % 5] += 1
    return tuple(c - B // 5 for c in cnt)
def f(M, c, d):
    if M % 5 == 2: return (-2*c[2]-2*c[3]-c[4]+2*d[1]-2*d[4]+1) % 5
    if M % 5 == 3: return (-2*c[2]+2*c[4]+d[1]+2*d[2]+2*d[3]) % 5
    if M % 5 == 4: return (c[2]+c[3]-2*c[4]-2*d[1]+d[2]+d[3]) % 5
cs = gks_cores(TMAX)
# consistency of the abacus construction with sizes
conv = {}
for v, sz in cs.items():
    lam, _ = core_partition(v)
    assert sum(lam) == sz, (v, sz, sum(lam))
    conv[v] = abacus_charges(lam)
same = sum(1 for v in cs if conv[v] == v)
print("cores", len(cs), "abacus(5*ceil(l/5) beads) charges equal GKS vector:", same)
ex = [(v, conv[v]) for v in list(cs)[:0]]
diffs = {}
for v in cs:
    a = conv[v]
    diffs.setdefault(tuple(a[i]-v[i] for i in range(5)), 0)
    diffs[tuple(a[i]-v[i] for i in range(5))] += 1
print("distinct abacus-minus-GKS offsets:", len(diffs), list(diffs.items())[:5])
for name, ch in (("GKS", lambda v: v), ("abacus", lambda v: conv[v])):
    bad = []
    bysize = {}
    for v, s in cs.items(): bysize.setdefault(s, []).append(v)
    for T in range(TMAX + 1):
        if T % 5 not in (2, 3, 4): continue
        h = [0] * 5
        for s1 in range(T + 1):
            for u in bysize.get(s1, []):
                for w in bysize.get(T - s1, []):
                    h[f(T, ch(u), ch(w))] += 1
        if len(set(h)) != 1: bad.append((T, h))
    print(name, "convention: totals T<=%d with f NOT equidistributed:" % TMAX, len(bad), bad[:4])
