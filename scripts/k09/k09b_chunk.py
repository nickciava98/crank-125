# Row 6 at the row-5 minimum: k09 screen (root of order t, then t^2) on Pi(J, E) in chunks (memory).
import sys, itertools, numpy as np, time
from k09_prodotti import prime1, rootL, coeff_batch
t, a, N, J, Emax = map(int, sys.argv[1:6]); CH = 20000
js = list(range(-J, J+1)); t0 = time.time()
Es = np.array([e for e in itertools.product(range(-Emax, Emax+1), repeat=len(js)) if sum(e) == 1], dtype=np.int64)
alive = np.ones(len(Es), dtype=bool)
print(f"t^a = {t}^{a}, N = {N}, |j| <= {J}, |e| <= {Emax}: {len(Es)} products", flush=True)
for L in (t, t*t):
    P = prime1(L); g = rootL(P, L, t)
    idx = np.nonzero(alive)[0]
    for c0 in range(0, len(idx), CH):
        sub = idx[c0:c0+CH]
        c = coeff_batch(Es[sub], js, lambda j: pow(g, j % L, P), N, P)
        alive[sub[c != 0]] = False
    print(f"  root of order {L} (P = {P}): {alive.sum()} products with D(g) = 0 mod P  [{time.time()-t0:.0f}s]", flush=True)
print("left after the screen:", int(alive.sum()), [tuple(int(x) for x in e) for e in Es[alive][:8]], flush=True)
