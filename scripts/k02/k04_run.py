import sys, numpy as np, itertools, time
from k04_gks import Exact, Mod, PR, is_zero
n = int(sys.argv[1])
ex = Exact(n); mods = [Mod(ex, P) for P in PR]
A5 = np.array([(0,)+a for a in itertools.product(range(5), repeat=4)], dtype=np.int64)
B5 = np.array(list(itertools.product(range(5), repeat=5)), dtype=np.int64)
Z = None
for md in mods:
    z = md.pair(md.Tmat(A5, 5), md.Pmat(B5, 5)) == 0
    Z = z if Z is None else Z & z
ia, ib = np.nonzero(Z)
print(f"n={n}: cores {len(ex.C)}; mod-5 candidate pairs {len(ia)} of {len(A5)*len(B5)}")
# exact confirmation of the mod-5 survivors
S5 = [(tuple(A5[i]), tuple(B5[j])) for i, j in zip(ia, ib) if is_zero(ex.V(tuple(A5[i]), tuple(B5[j]), 5), 5)]
print("exact mod-5 survivors:", len(S5))
from collections import Counter
print("by a:", Counter(a for a, _ in S5).most_common(8))
print("a = 0:", sum(1 for a, _ in S5 if not any(a)), " b constant:", sum(1 for _, b in S5 if len(set(b)) == 1))
