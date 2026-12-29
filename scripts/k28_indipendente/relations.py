# Find mod-5 affine relations among the coordinates of S from a sample (or all partitions for small n).
# Output spec: line1 "d k_0 ... k_{d-1}" kept coords; then for each dropped coord D: "D const c_0 ... c_14"
# meaning S_D == const + sum c_i S_i (mod 5) with c supported on kept coords. C verifies on all partitions.
import sys, random
sys.path.insert(0, sys.path[0])
from ref import S, partitions
from span_sample import rand_part, rank_mod5
n = int(sys.argv[1]); N = int(sys.argv[2]); out = sys.argv[3]
if N == 0:
    vs = [S(l) for l in partitions(n)]
else:
    random.seed(7); vs = [S(rand_part(n)) for _ in range(N)]
v0 = vs[0]
rk, basis = rank_mod5([[(a - b) % 5 for a, b in zip(v, v0)] for v in vs[1:]])
piv = [next(c for c in range(15) if r[c]) for r in basis]
dropped = [c for c in range(15) if c not in piv]
with open(out, "w") as f:
    f.write(" ".join(map(str, [len(piv)] + piv)) + "\n")
    for D in dropped:
        coef = [0] * 15
        for r, p in zip(basis, piv): coef[p] = r[D] % 5
        const = (v0[D] - sum(coef[i] * v0[i] for i in range(15))) % 5
        f.write(" ".join(map(str, [D, const] + coef)) + "\n")
print(open(out).read())
