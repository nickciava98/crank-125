# Cross-check v7.c 'single' against an exact Python count vector N[t], t mod 125, at n=124
# (model validated against brute force by check_v7_small.py); also brute force over all
# partitions of n=24 for a full-distribution check of the Python model at a larger n.
import sys, subprocess, random
import numpy as np
sys.path.insert(0, '.')
from v7lib import *
P = 536870501; w = 282700567
n = 124
cs = [(c, (n - t) // 5) for c, t in cores(n, 20) if (n - t) % 5 == 0]
def exact_counts(a, b):
    a = [0] + list(a)
    Q = np.zeros((25, 125), dtype=np.int64); Q[0, 0] = 1
    for r in range(5):
        Nx = np.zeros_like(Q)
        for m in range(25):
            for M in range(25 - m):
                Nx[M + m] += p(m) * np.roll(Q[M], (b[r] * m) % 125)
        Q = Nx
    N = np.zeros(125, dtype=np.int64)
    for c, M in cs:
        s = sum(a[r] * c[r] for r in range(5)) % 125
        N += np.roll(Q[M], s)
    return N
random.seed(7); bad = 0
for trial in range(12):
    a = [random.randrange(125) for _ in range(4)]; b = [random.randrange(125) for _ in range(5)]
    if trial == 0: a = [0, 0, 0, 0]; b = [0, 0, 0, 0, 1]
    N = exact_counts(a, b); assert N.sum() == p(124)
    out = subprocess.run(["./v7", str(P), "single"] + [str(x) for x in a + b], capture_output=True, text=True).stdout.split()
    got = {int(out[i]): int(out[i + 1]) for i in range(0, len(out), 2)}
    for L in (5, 25, 125):
        wl = pow(w, 125 // L, P)
        ev = sum(int(N[t]) * pow(wl, t, P) for t in range(125)) % P
        bad += (ev != got[L])
print("v7.c vs exact Python counts at n=124: 36 evaluations, mismatches =", bad)
# brute force at n=24: full residue distribution of s mod 125 from partitions vs model
bp = brute_pairs(24); gp = gf_pairs(24); ok = True
for trial in range(20):
    a = [0] + [random.randrange(125) for _ in range(4)]; b = [random.randrange(125) for _ in range(5)]
    ok &= counts_from_pairs(bp, a, b, 125) == counts_from_pairs(gp, a, b, 125)
print("n=24 brute-force distribution == model distribution (20 random a,b):", ok)
