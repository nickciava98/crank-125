"""Level-t zero pairs from the reduced tables (numpy, for small cases and as a reference for the C tester).
Counts the superset of zero pairs (zero in both primes) over all a (a_0 = 0, mod t) and multisets b, by expanding the
reductions: a != 0 Galois-normal -> t(t-1) forms k(a + u iota) with b -> kb; a = 0 -> t forms u iota.
Usage: pairs_small.py t n"""
import sys, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
t, n = int(sys.argv[1]), int(sys.argv[2])
R = np.load(os.path.join(HERE, f"reps_{t}_{n}.npz"))
Wt = np.load(os.path.join(HERE, f"wtab_{t}_{n}.npz"))
PR = [int(x) for x in R["PR"]]
A, T1, T2, M = R["A"], R["T1"], R["T2"], R["MULT"]
W1, W2 = Wt["W1"], Wt["W2"]
V1 = (T1.astype(np.int64) @ W1.T.astype(np.int64)) % PR[0]   # < 2^42 per term, J+1 <= 512 terms: < 2^51
V2 = (T2.astype(np.int64) @ W2.T.astype(np.int64)) % PR[1]
cores = np.fromfile(os.path.join(HERE, f"cores_{t}_{n}.bin"), dtype=np.int16).reshape(-1, t + 1)
cnt = np.bincount(cores[:, 0].astype(np.int64), minlength=n // t + 1)


def nrm(v, P):
    lead = int(v[np.nonzero(v)[0][0]])
    return v * pow(lead, P - 2, P) % P


key0 = np.concatenate([nrm(cnt % PR[0], PR[0]), nrm(cnt % PR[1], PR[1])])
I0 = int(np.nonzero((np.concatenate([T1, T2], axis=1) == key0).all(1))[0][0])
Zm = (V1 == 0) & (V2 == 0)
tot = 0
for i in range(len(A)):
    z = int(Zm[i].sum())
    if not z: continue
    # members of the class: M[i] Galois-normal a's; the class of a = 0 may contain other a's
    is0 = i == I0
    tot += z * (t * (t - 1) * (M[i] - 1) + t if is0 else t * (t - 1) * M[i])
nz = len(R["ZEROT"])
print(f"t={t} n={n}: classes {len(A)}, classes with zeros {int(Zm.any(1).sum())}, "
      f"zero pairs (rep, b) {int(Zm.sum())}; a with T_a = 0: {nz} (every b is a zero for them)")
print(f"expanded zero pairs over all (a mod t, a_0 = 0; multiset b): {tot}")
