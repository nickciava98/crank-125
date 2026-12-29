"""Universal forms for t = 11, n = 116: a (phase/Galois normal, a_0 = a_1 = 0) with a.c equidistributed mod 11 on the
11-cores of every size 116 - 11 j (then V(a, b) = 0 for every b).  Filter on the smallest sizes, then all sizes, exactly."""
import itertools, numpy as np
t, n = 11, 116
R = np.fromfile("cores_11_116.bin", dtype=np.int16).reshape(-1, t + 1).astype(np.int64)
J = R[:, 0]; C = R[:, 1:] % t
cnt = np.bincount(J)
order = sorted(range(cnt.size), key=lambda j: cnt[j])
small = [j for j in order if cnt[j] <= 2000][:3]
print("cores per j:", cnt.tolist(), "filter on j =", small)
cand = []
grid = np.array(list(itertools.product(range(t), repeat=6)), dtype=np.int64)       # a_5..a_10
for head in itertools.product(range(t), repeat=3):                                  # a_2..a_4
    a = np.concatenate([np.tile(np.array((0, 0) + head), (len(grid), 1)), grid], axis=1)
    ok = np.ones(len(a), dtype=bool)
    for j in small:
        E = (a @ C[J == j].T) % t                                                    # (na, ncores_j)
        h = np.stack([(E == r).sum(1) for r in range(t)], 1)
        ok &= (h == cnt[j] // t).all(1) if cnt[j] % t == 0 else False
    cand += [tuple(x) for x in a[ok]]
print("candidates after small sizes:", len(cand))
univ = []
for a in cand:
    e = (C @ np.array(a)) % t
    if all((np.bincount(e[J == j], minlength=t) == cnt[j] // t).all() for j in range(cnt.size)): univ.append(a)
nz = lambda a: next(x for x in a if x)
print("universal forms (a_0..a_10):", len(univ))
for a in univ: print(" ", a, "Galois-normal" if nz(a) == 1 else "")
