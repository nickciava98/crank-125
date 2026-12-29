"""Level-11 survivors of g11.py -> base pairs for the CC test at level t^2 (cc_lift.py format {a: set(b)}, a = (a_1..a_{t-1})).
At level t^2 the phase iota is not a symmetry (iota.c = |core| only mod t), so every tested Galois-normal a gives the t
forms a + u iota, u = 0..t-1; Galois (k in F_t^*, then 1 + t h on the lifts) and conjugation stay exact.
Usage: mk_surv.py t n out.pkl"""
import sys, os, glob, pickle
import numpy as np
from collections import defaultdict
t, n, OUTF = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
HERE = os.path.dirname(os.path.abspath(__file__))
S = defaultdict(set)
for fn in sorted(glob.glob(os.path.join(HERE, "..", f"out{t}_{n}", "s_*.npz"))):
    Z = np.load(fn)
    for a, bi in zip(Z["A"], Z["B"]):
        S[tuple(int(x) for x in a)].add(int(bi))
import itertools
B = list(itertools.combinations_with_replacement(range(t), t))
out = {}
for a, bs in S.items():
    full = np.array((0, 0) + a)
    for u in range(t):
        f = tuple(int(x) for x in (full + u * np.arange(t)) % t)
        assert f[0] == 0
        out[f[1:]] = {B[i] for i in bs}
pickle.dump(out, open(OUTF, "wb"))
print(f"t={t} n={n}: {len(S)} tested a's with zeros -> {len(out)} forms, {sum(len(v) for v in out.values())} base pairs")
