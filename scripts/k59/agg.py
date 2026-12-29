"""Aggregate the per-slice outputs of g11.py: zero pairs (zero in four primes) over all (a mod t with a_0 = 0, multiset
b), expanding the reductions: a != 0 Galois-normal -> t(t-1) forms k(a + u iota) with b -> kb; a = 0 -> t forms u iota.
Usage: agg.py t n"""
import sys, os, glob
import numpy as np
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
t, n = int(sys.argv[1]), int(sys.argv[2])
files = sorted(glob.glob(os.path.join(HERE, f"out{t}_{n}", "s_*.npz")))
na = naw = nu = nh = 0; tot = 0; reps = 0; per_a = Counter(); wt = {}; univ = []
for fn in files:
    Z = np.load(fn)
    na += int(Z["NA"]); naw += int(Z["NAW"]) if "NAW" in Z.files else 0; nu += int(Z["NUNIV"]); nh += int(Z["NHITS"])
    univ += [tuple(x) for x in Z["UNIVA"]]
    for a, w in zip(Z["A"], Z["WT"] if "WT" in Z.files else []):  # 4 slices of an earlier run: no zeros, no WT
        key = tuple(int(x) for x in a)
        per_a[key] += 1; wt[key] = int(w)
for a, z in per_a.items():
    reps += z * wt[a]
    tot += z * wt[a] * (t if not any(a) else t * (t - 1))
print(f"t={t} n={n}: slices {len(files)}, tested a's {na} (weighted {naw} = Galois-normal a's), universal (T=0 mod q1,q2) {nu}, kernel hits {nh}")
print(f"zero pairs among Galois-normal a's (weighted): {reps}; tested a's with zeros {len(per_a)}")
hist = Counter(per_a.values())
print("a's by number of zero multisets b:", dict(sorted(hist.items())))
print(f"expanded zero pairs over all (a mod t, a_0 = 0; multiset b): {tot}")
