# Row 6, Pi(3,5) at large N, split in parts for parallel runs: same screen as k09b_chunk.py (root of order t, then t^2;
# a nonzero value in F_P proves that D_e is not equidistributed, a zero is only a candidate), on the vectors
# with index = part (mod parts).  Output: survivors at each level, as indices into the sorted list of vectors.
import sys, itertools, numpy as np, time
from k09_prodotti import prime1, rootL, coeff_batch
t, a, N, J, Emax, part, parts = map(int, sys.argv[1:8]); CH = 5000
js = list(range(-J, J+1)); t0 = time.time()
Es = np.array([e for e in itertools.product(range(-Emax, Emax+1), repeat=len(js)) if sum(e) == 1], dtype=np.int64)
sel = np.arange(part, len(Es), parts)
alive = np.zeros(len(Es), dtype=bool); alive[sel] = True
print(f"t^a = {t}^{a}, N = {N}, |j| <= {J}, |e| <= {Emax}: {len(Es)} products, part {part}/{parts}: {len(sel)}", flush=True)
for L in (t, t*t):
    P = prime1(L); g = rootL(P, L, t)
    idx = np.nonzero(alive)[0]
    for c0 in range(0, len(idx), CH):
        sub = idx[c0:c0+CH]
        c = coeff_batch(Es[sub], js, lambda j: pow(g, j % L, P), N, P)
        alive[sub[c != 0]] = False
    print(f"  root of order {L} (P = {P}): {alive.sum()} products with D(g) = 0 mod P  [{time.time()-t0:.0f}s]", flush=True)
    print("  survivors", [int(i) for i in np.nonzero(alive)[0]], flush=True)
print("done", flush=True)
