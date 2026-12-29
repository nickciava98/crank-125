# Brute-force validation at small n of the fft5 output (zeros list) and of the kernel reduction.
import sys, itertools, random
sys.path.insert(0, sys.path[0])
from ref import S, partitions
from collections import Counter
n = int(sys.argv[1]); relf = sys.argv[2]; zf = sys.argv[3]
rel = open(relf).read().split("\n")
keep = list(map(int, rel[0].split()))[1:]
KD = len(keep)
vecs = [S(l) for l in partitions(n)]
red = Counter(tuple(v[k] % 5 for k in keep) for v in vecs)
def equi(ap):  # ap: coefficients on kept coords
    c = [0] * 5
    for v, m in red.items(): c[sum(a * x for a, x in zip(ap, v)) % 5] += m
    return len(set(c)) == 1
def equi_full(a, M=5):
    c = Counter(sum(x * y for x, y in zip(a, v)) % M for v in vecs)
    return len(c) == M and len(set(c.values())) == 1
zeros = set()
for line in open(zf):
    t = list(map(int, line.split())); zeros.add(tuple(t[1:]))
# 1) each FFT zero is truly equidistributed
bad = [z for z in zeros if not equi(z)]
print("fft zeros", len(zeros), "not truly equidistributed:", len(bad))
# 2) exhaustive over several coordinate subsets of size 7: brute set == fft zeros restricted
random.seed(3)
subsets = [tuple(range(7)), tuple(range(6, 13))] + [tuple(sorted(random.sample(range(KD), 7))) for _ in range(4)]
for sub in subsets:
    found = set()
    for vals in itertools.product(range(5), repeat=len(sub)):
        ap = [0] * KD
        for i, x in zip(sub, vals): ap[i] = x
        if any(ap) and equi(ap): found.add(tuple(ap))
    fz = {z for z in zeros if all(z[i] == 0 for i in range(KD) if i not in sub)}
    print("subset", sub, "brute", len(found), "fft", len(fz), "match", found == fz)
# 3) kernel reduction: random full a in F_5^15 vs reduced a'
dl = [list(map(int, l.split())) for l in rel[1:] if l.strip()]
ok = 0
for _ in range(3000):
    a = [random.randrange(5) for _ in range(15)]
    if random.random() < 0.5:  # bias towards lifts of zeros
        z = random.choice(sorted(zeros)); a = [0] * 15
        for i, k in enumerate(keep): a[k] = z[i]
        for d in dl: 
            ad = random.randrange(5); a[d[0]] = ad
            for i, k in enumerate(keep): a[k] = (a[k] - ad * d[2 + k]) % 5
    ap = [a[k] for k in keep]
    for d in dl:
        for i, k in enumerate(keep): ap[i] = (ap[i] + a[d[0]] * d[2 + k]) % 5
    ok += (equi_full(a) == (any(ap) and tuple(ap) in zeros))
print("kernel reduction agreement", ok, "/ 3000")
print("F_5^15 equidistributed vectors:", len(zeros) * 5 ** len(dl), "lines:", len(zeros) * 5 ** len(dl) // 4)
