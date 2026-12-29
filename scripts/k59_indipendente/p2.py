"""Point 2: symmetries (i)-(iv) at t=11, n=116, exact (distributions over Z/11)."""
import random
import sys
import time

import numpy as np

from common import T_dist, V_dist, W_dist, load_cores, multisets, partition_numbers

t, n = 11, 116
t0 = time.time()
sizes, C = load_cores(t, n)
J = n // t
p = partition_numbers(n)
print(f"cores of size <=116, =116 mod 11: {len(C)} (counts per size match generating function) "
      f"[{time.time() - t0:.1f}s]")
assert p[n] == 1188908248 and p[n] % 121 == 0
assert all(((np.arange(t) @ C.T) - sizes) % t == 0)  # iota.c = |kappa| mod 11

rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)
NA = int(sys.argv[2]) if len(sys.argv) > 2 else 200
iota = np.arange(t)
ones = np.ones(t, dtype=np.int64)
fail = {"i": 0, "ii": 0, "iii": 0, "iv": 0, "total": 0}
ms_all = multisets(t)
for _ in range(NA):
    a = np.array([0] + [rnd.randrange(t) for _ in range(t - 1)], dtype=np.int64)
    T = T_dist(a, sizes, C, t, n)
    u = rnd.randrange(1, t)
    if not np.array_equal(T_dist((a + u * ones) % t, sizes, C, t, n), T):
        fail["i"] += 1
    u = rnd.randrange(1, t)
    T2 = T_dist((a + u * iota) % t, sizes, C, t, n)
    if not np.array_equal(T2, np.roll(T, (6 * u) % t, axis=1)):
        fail["ii"] += 1
    if not np.array_equal(T_dist((-a[::-1]) % t, sizes, C, t, n), T):
        fail["iii"] += 1
    b = rnd.choice(ms_all)
    W = W_dist(b, t, J, p)
    V = V_dist(T, W, t)
    if sum(V) != p[n]:
        fail["total"] += 1
    k = rnd.randrange(2, t)
    kb = sorted((k * x) % t for x in b)
    Vk = V_dist(T_dist((k * a) % t, sizes, C, t, n), W_dist(kb, t, J, p), t)
    # sigma_k: omega^r -> omega^{kr}: N'_{k r} = N_r
    if any(Vk[(k * r) % t] != V[r] for r in range(t)):
        fail["iv"] += 1
print(f"forms tested={NA} failures={fail} time={time.time() - t0:.1f}s")
print("POINT2", "CONFERMA" if not any(fail.values()) else "DISACCORDO")
