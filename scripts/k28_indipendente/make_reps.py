# From the reduced zero list (a' in F_5^KD) build all a in F_5^15 with a.S equidistributed mod 5,
# grouped into lines; print one representative per line (first nonzero coordinate = 1).
import sys
relf, zf = sys.argv[1], sys.argv[2]
rel = [l for l in open(relf).read().split("\n") if l.strip()]
keep = list(map(int, rel[0].split()))[1:]
dl = [list(map(int, l.split())) for l in rel[1:]]
import itertools
vecs = set()
for line in open(zf):
    ap = list(map(int, line.split()))[1:]
    for ads in itertools.product(range(5), repeat=len(dl)):
        a = [0] * 15
        for i, k in enumerate(keep): a[k] = ap[i]
        for d, ad in zip(dl, ads):
            a[d[0]] = ad
            for k in keep: a[k] = (a[k] - ad * d[2 + k]) % 5
        vecs.add(tuple(a))
reps = set()
for a in vecs:
    f = next(x for x in a if x); inv = pow(f, -1, 5)
    reps.add(tuple(x * inv % 5 for x in a))
assert len(vecs) == 4 * len(reps)
for r in sorted(reps): print(" ".join(map(str, r)))
print("vectors", len(vecs), "lines", len(reps), file=sys.stderr)
